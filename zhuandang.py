#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
轉檔小精靈（原名：小檔資料夾）— DaVinci Resolve 腳本（Workspace > Scripts > Utility > 轉檔小精靈）
Sigma Color Grading

1. 分析大檔資料夾，自動找出每張卡（卡號層）
2. 在小檔資料夾建立對應結構（只到卡號層）
3. Media Pool 依相同結構建分類夾並匯入大檔
4. 每張卡建一條 timeline，可個別加 LUT（加在每支片段第 1 個節點）
5. 每條 timeline 加一個輸出工作（Individual clips）到對應卡號資料夾
6. 輸出後把 Resolve 加的檔名後綴（C0001_00951840.mov）改回原檔名（C0001.mov）
7. 改名／整理：小檔資料夾與 timeline 可以照規則批次改名、換分層順序；已建好的小檔資料夾可以照新規則搬過去

不移動、不改名、不刪除任何大檔。每批處理完自動存專案。
安裝：放到 ~/Library/Application Support/Blackmagic Design/DaVinci Resolve/Fusion/Scripts/Utility/
自動更新：開啟時檢查 GitHub 公開專案 zhuandang-jingling 的 latest.json（12 小時最多一次），問過才更新
"""

import hashlib
import json
import os
import re
import shutil
import struct
import sys
import tempfile
import time
import unicodedata
import uuid
from collections import Counter

VERSION = "1.33"

VIDEO_EXT = {".mp4", ".mov", ".mxf", ".mts", ".m2ts", ".avi", ".mkv",
             ".braw", ".r3d", ".crm", ".ari", ".arx", ".insv"}
# 卡片內層資料夾：往上收到卡號層時會被略過
INNER_EXACT = {"PRIVATE", "M4ROOT", "CLIP", "XDROOT", "CONTENTS", "CLIPS001",
               "AVCHD", "BDMV", "STREAM", "DCIM", "UNTITLED", "SD_CARD",
               "NO NAME", "VIDEO", "CLIPS"}
INNER_RE = [re.compile(p, re.I) for p in (
    r"^DJI_\d+",              # DJI_001、DJI_001_X01
    r"^CLIP\d*$",
)]
# 不掃描的資料夾（縮圖、機內 proxy、雜項）
SKIP_DIRS = {"THMBNL", "GENERAL", "SUB", "THUMBNAIL", "PROXY", "CACHECLIP",
             "MISC", "AVF_INFO", "CANONMSC", "$RECYCLE.BIN",
             "SYSTEM VOLUME INFORMATION"}

MIN_SIZE = 1024 * 1024          # 小於 1MB 視為壞檔，略過
PHOTO_EXT = {".jpg", ".jpeg", ".heic", ".hif", ".arw", ".dng", ".cr2", ".cr3", ".nef", ".raf", ".orf", ".rw2", ".png", ".tif", ".tiff"}
BAD_NAME_RE = re.compile(r"\.RSV\.|^\._", re.I)  # Sony 錄影中斷暫存檔等

# 不是大檔的資料夾（小檔、聲音、報表、專案檔），任何層級都略過
NOT_SOURCE_RE = re.compile(r"(?i)(daily_?proxy|source_?proxy|^\d*_?proxy$|sound|audio|report|場記|"
                           r"_project$|^\d*_?project$|^edit$|cacheclip|diskspeedtest)")
SOURCE_DIR_RE = re.compile(r"(?i)(video_?source|source_?video)")
# 名稱屬於「小檔／快取」的資料夾：裡面有影片是正常的，略過時不用警示
PROXY_DIR_RE = re.compile(r"(?i)(daily_?proxy|source_?proxy|^\d*_?proxy$|cacheclip)")
# 看起來是影片、但這個工具不處理的副檔名：出現時要提醒，不能安靜略過
MAYBE_VIDEO_EXT = {".m4v", ".mpg", ".mpeg", ".wmv", ".webm", ".3gp", ".360", ".nev", ".rmf", ".dng",
                   ".cine", ".mlv", ".dv", ".vob", ".flv", ".mod", ".tod"}
DCF_RE = re.compile(r"^\d{3}[A-Z0-9_]{5}$", re.I)   # 相機 DCF 資料夾：100MEDIA、100CANON、101MSDCF
# 卡號：1～3 個英文字母接 2～4 位數字（A001、X04（後訪）、U01）
CARD_ID_RE = re.compile(r"^[A-Za-z]{1,3}\d{2,4}(?!\d)")
# 記憶卡最上層會有的資料夾：有這些的資料夾就是「整張卡」
VOL_MARKS = {"DCIM", "M4ROOT", "PRIVATE", "XDROOT", "CONTENTS", "AVCHD"}
DNG_SEQ_MIN = 24                 # 同一個資料夾有這麼多 .dng 才可能是 CinemaDNG 影片；少量的是照片
RECENT_SEC = 120                 # 這麼短時間內才寫入的檔案，可能還在拷貝
LAST_SCAN = {"problems": [], "seen": 0, "used": 0}   # 最近一次分析的核對結果

PROXY_NAMES = ("5_Daily_Proxy", "05_Daily_Proxy", "Daily_Proxy", "Proxy")
CHECK_BIN = "_Proxy_Check"    # 檢查用：匯入的小檔與「小檔對照」timeline
TL_BIN = "_Proxy_Timelines"   # timeline 放這裡，底下照大檔來源分層（日期／機器）
LUT_DIRS = ["/Library/Application Support/Blackmagic Design/DaVinci Resolve/LUT",
            os.path.expanduser("~/Library/Application Support/Blackmagic Design/DaVinci Resolve/LUT")]
SETTINGS_PATH = os.path.expanduser("~/Library/Application Support/SigmaProxyFolders/settings.json")
# 圖文說明書：安裝程式會放在這裡（DMG 裡也有一份）
MANUAL_PATH = os.path.expanduser("~/Library/Application Support/SigmaProxyFolders/轉檔小精靈使用說明書.html")
APP_NAME = "轉檔小精靈"
# 腳本裝在這裡（安裝程式放的位置；自動更新會換這個檔）
INSTALL_PATH = os.path.expanduser(
    "~/Library/Application Support/Blackmagic Design/DaVinci Resolve/Fusion/Scripts/Utility/轉檔小精靈.py")
# 自動更新：版本資訊放在 GitHub 公開專案，不用登入就能讀
UPDATE_URL = os.environ.get("PF_UPDATE_URL") or \
    "https://raw.githubusercontent.com/a241980241980-ops/zhuandang-jingling/main/latest.json"
UPDATE_EVERY = 12 * 3600          # 開啟時最多 12 小時檢查一次
UPDATE_BACKUP_DIR = os.path.expanduser("~/Library/Application Support/SigmaProxyFolders/舊版備份")

# 「使用說明」「常見問題」視窗的內容（說明書沒裝到時也看得到）
_H = "<style>body{font-size:14px;line-height:150%} h2{font-size:17px;margin:14px 0 6px} td,th{padding:4px 8px;vertical-align:top} th{background:#3a3a3a;color:#fff;text-align:left} .n{color:#e8833a;font-weight:bold}</style>"
GUIDE_HTML = _H + """
<h2>四步做完小檔</h2>
<p><span class="n">①</span> 選資料夾：「原始素材（大檔）」選攝影機原檔的資料夾（選專案資料夾也可以，會自動找 01_Source_Video）；「小檔要放哪裡」選小檔的位置，要在大檔資料夾外面。</p>
<p><span class="n">②</span> 按「分析素材」：列出每張卡和影片支數，有問題會跳出「請注意」視窗。</p>
<p><span class="n">③</span> 確認：清單的「小檔進度」看哪些卡做過了；要加 LUT 就點選卡再套用，套用時 Resolve 調色頁會直接顯示那張卡第一支的樣子。格式平常用 ProRes 422 Proxy、畫面大小 1920×1080。分層一般不用改，想看會怎麼分就按「看預覽／變更分層…」。</p>
<p><span class="n">④</span> 按「開始做小檔」：建資料夾、匯入、建 timeline、排進 Deliver 輸出佇列，再由你到 Deliver 按輸出。勾「排好後直接開始輸出」就一次做完。</p>
<h2>做完之後</h2>
<p>紀錄區最後一行會核對支數，例：「大檔 20 支｜Media Pool 裡 20 支｜timeline 上 20 支」，數字對得上就是沒漏。</p>
<p>同一批素材再按一次「開始做小檔」不會重複輸出，只做新的卡和有問題的卡。</p>
<p>大檔一律不會被搬動、改名或刪除。</p>
"""
FAQ_HTML = _H + """
<h2>看到警示怎麼辦</h2>
<table border="1" cellspacing="0">
<tr><th>警示</th><th>怎麼做</th></tr>
<tr><td>錄影中斷留下的暫存檔（.RSV）</td><td>用 Sony Catalyst Browse 修復後再分析</td></tr>
<tr><td>空檔／小於 1MB 的壞檔</td><td>去記憶卡確認，需要就重拷</td></tr>
<tr><td>大檔可能不完整</td><td>重新拷貝這支</td></tr>
<tr><td>剛剛才寫入，可能還在拷貝中</td><td>等拷完再按「分析素材」</td></tr>
<tr><td>卡片資料夾裡沒有任何影片</td><td>確認這張卡拷完了沒</td></tr>
<tr><td>資料夾讀不到</td><td>確認硬碟還掛著、有讀取權限</td></tr>
<tr><td>資料夾名稱看起來不是大檔</td><td>名稱有 sound、audio、proxy 的資料夾會略過；是大檔就改名稱，或直接選它</td></tr>
<tr><td>同一個資料夾有同名的影片</td><td>把其中一支移到別的資料夾</td></tr>
<tr><td>檔案同名會互相覆蓋</td><td>在「看預覽／變更分層…」打開「卡號層」，或調整改名規則</td></tr>
<tr><td>改名規則會讓資料夾混進不同卡的小檔</td><td>加一條規則，把其中一個改成別的名稱</td></tr>
<tr><td>LUT 只套上 x／y 支</td><td>確認 LUT 檔還在 Resolve 的 LUT 資料夾</td></tr>
<tr><td>有輸出工作沒有完成</td><td>再按一次「開始做小檔」，會重新排</td></tr>
</table>
<h2>常見狀況</h2>
<table border="1" cellspacing="0">
<tr><th>狀況</th><th>怎麼做</th></tr>
<tr><td>Scripts 選單裡看不到轉檔小精靈</td><td>要用 Resolve Studio；關掉 Resolve 再開。還是沒有就用安裝程式的「檢查環境」，或移除後重裝</td></tr>
<tr><td>又拷了新的卡</td><td>再按「分析素材」「開始做小檔」，只做新的卡</td></tr>
<tr><td>輸出到一半當掉或被取消</td><td>重開專案再按「開始做小檔」，沒做完、太短的小檔會重轉</td></tr>
<tr><td>想換規格整批重轉</td><td>進階設定勾「已有小檔也重新輸出」，再按「開始做小檔」</td></tr>
<tr><td>想改小檔資料夾的名稱或分層</td><td>用「改名／整理…」，不要自己在 Finder 搬</td></tr>
<tr><td>專案的時間線解析度被改掉</td><td>有排輸出時會設成小檔尺寸；調光前改回來，或小檔用專門的專案做（1.26 起小檔都齊、沒排輸出時不會改）</td></tr>
<tr><td>按「開始做小檔」說 Resolve 正在輸出</td><td>等 Deliver 輸出完（或按停止）再按「開始做小檔」，避免改到正在輸出的工作</td></tr>
<tr><td>改了大檔資料夾或日期，記錄區說「先重新分析」</td><td>正常：會先照新的大檔資料夾重新分析，再執行</td></tr>
<tr><td>只有照片的資料夾（合照、photo）</td><td>不算問題，會略過</td></tr>
<tr><td>想知道有沒有新版</td><td>開啟時會自動檢查（12 小時一次）；也可以隨時按主視窗下面的「檢查更新」</td></tr>
<tr><td>小檔資料夾在大檔資料夾裡面，被擋下</td><td>1.25 起小檔資料夾要放在大檔資料夾外面：在 Finder 把它搬到大檔資料夾旁邊，再重新選「小檔要放哪裡」</td></tr>
<tr><td>只有幾支小檔不見或壞掉</td><td>再按「開始做小檔」，只補缺的那幾支，好的小檔不會被覆蓋</td></tr>
<tr><td>輸出佇列裡的舊工作不見了</td><td>重新排好工作後，同一條 timeline、同一個資料夾裡被取代、還沒輸出的舊工作會刪掉，記錄區有寫</td></tr>
<tr><td>更新後想退回舊版</td><td>舊版留在「應用程式支援／SigmaProxyFolders／舊版備份」，或用舊的 DMG 重新安裝</td></tr>
</table>
"""

# 規格：顯示名稱 → (副檔名, codec)
FORMATS = [
    ("ProRes 422 Proxy (.mov)", "mov", "ProRes422P"),
    ("ProRes 422 LT (.mov)", "mov", "ProRes422LT"),
    ("ProRes 422 (.mov)", "mov", "ProRes422"),
    ("ProRes 422 HQ (.mov)", "mov", "ProRes422HQ"),
    ("ProRes 4444 (.mov)", "mov", "ProRes4444"),
    ("ProRes 4444 XQ (.mov)", "mov", "ProRes4444XQ"),
    ("H.264 (.mp4)", "mp4", "H264"),
    ("H.265 (.mp4)", "mp4", "H265"),
    ("DNxHR LB (.mov)", "mov", "DNxHRLB"),
]
OLD_FMT = {"ProRes Proxy (.mov)": "ProRes 422 Proxy (.mov)"}
# 解析度：固定尺寸（寬×高），比例和素材不同時照 FITS 放進畫面；原尺寸／一半照素材比例
RESOLUTIONS = [("1920×1080", (1920, 1080)), ("1280×720", (1280, 720)), ("960×540", (960, 540)),
               ("2560×1440", (2560, 1440)), ("3840×2160", (3840, 2160)),
               ("1080×1920（直式）", (1080, 1920)), ("720×1280（直式）", (720, 1280)),
               ("原尺寸", -1), ("原尺寸一半", -2)]
OLD_RES = {"1080（短邊）": "1920×1080", "720（短邊）": "1280×720", "540（短邊）": "960×540"}
RES_PRESET = "依輸出預設"
# 比例和輸出尺寸不同時怎麼放進畫面（Resolve 的 Mismatched resolution 設定）
FITS = [("Fit　完整放入（補黑邊）", "scaleToFit"), ("Fill　填滿畫面（裁掉超出）", "scaleToCrop"),
        ("Stretch　拉伸填滿（會變形）", "stretch"), ("不縮放　置中裁切", "centerCrop")]
# 聲音軌道：Same as Source＝Channels 選「Same as source」（預設檔裡 RecordAudioNumChannels = -1）
ATRACKS = [("同來源（Same as Source）", -1), ("立體聲（2 聲道）", 2)]
# Resolve 腳本 API 不能直接設聲音 Channels，只能匯入這份輸出預設再套用
# 檔名：UsePrefixAndSuffixFromSrc = 1 ＝ File 分頁「Filename uses: Source name」，輸出直接用原檔名（不加影格後綴）
# （2026-12-06 在 Resolve 21.2.1 介面存出 Same as source 預設後匯出的內容）
PRESET_XML = r"""<?xml version="1.0" encoding="UTF-8"?>
<!--DbAppVer="21.2.1.0007" DbPrjVer="17"-->
<SyRecordInfo DbId="{DBID}">
 <FieldsBlob>00000001000000080000002a00550073006500540069006d0065006c0069006e0065005200650073006f006c007500740069006f006e0000000100010000002800550073006500540069006d0065006c0069006e0065004600720061006d0065005200610074006500000001000100000026005300750062007400690074006c0065005200650063006f007200640043006f00640065006300000002006d73633100000028005300750062007400690074006c0065004500780070006f007200740046006f0072006d006100740000000200000000030000002a005200650063006f007200640041007500640069006f00530061006d0070006c0065005200610074006500000002000000bb800000005e005200650063006f007200640041007500640069006f004e006f0072006d0061006c0069007a006100740069006f006e004f007500740070007500740054007200610063006b00730045006e00610062006c0065005300740061007400650000000c000000001700000001000000010000000200300000000200000000010000002800490073005200650063006f007200640041006c007000680061005000720065006d0075006c0074000000010001000000240043007500730074006f006d00500072006500730065007400490063006f006e00490064000000020000000001</FieldsBlob>
 <Session/>
 <Timeline/>
 <UniqueSequenceId/>
 <ReplaceHoleWithBlank>0</ReplaceHoleWithBlank>
 <ApplyWfmDuringRecord>0</ApplyWfmDuringRecord>
 <DisableCcDuringRecording>0</DisableCcDuringRecording>
 <DisablePtzDuringRecording>0</DisablePtzDuringRecording>
 <RecordStartFrame>0</RecordStartFrame>
 <RecordEndFrame>0</RecordEndFrame>
 <RecordTotalFrame>0</RecordTotalFrame>
 <RecordOldFrame>0</RecordOldFrame>
 <RecordNewFrame>0</RecordNewFrame>
 <RecordAllowDupImg>1</RecordAllowDupImg>
 <RecordClipUniqueName>false</RecordClipUniqueName>
 <RecordClipUniqueNameStyle>0</RecordClipUniqueNameStyle>
 <RecordDigit>8</RecordDigit>
 <RecordBitDepth>10</RecordBitDepth>
 <RecordAsFloat>false</RecordAsFloat>
 <FormatWidth>1920</FormatWidth>
 <FormatHeight>1080</FormatHeight>
 <FormatPixelAspectRatio>1</FormatPixelAspectRatio>
 <FormatOption>-1</FormatOption>
 <RecordTargetDir/>
 <RecordUseTgtTimeCode>0</RecordUseTgtTimeCode>
 <RenderAtSourceResolution>false</RenderAtSourceResolution>
 <RecordSetTimelineTimecode>false</RecordSetTimelineTimecode>
 <UseRecordClipStartFrame>false</UseRecordClipStartFrame>
 <RecordClipStartFrame>1</RecordClipStartFrame>
 <RecordPrefix>%{Source Name}</RecordPrefix>
 <RecordSuffix/>
 <RecordFormatType>mov</RecordFormatType>
 <RecordFormatSubType>apco</RecordFormatSubType>
 <RecordInFieldMode>false</RecordInFieldMode>
 <RecordDataLevel>DATA_LEVEL_AUTO</RecordDataLevel>
 <RecordQuality>4</RecordQuality>
 <RecordFPS>24</RecordFPS>
 <StereoRender>false</StereoRender>
 <StereoRenderFrameMeshMode>-1</StereoRenderFrameMeshMode>
 <StereoRenderBothEyesSeparately>true</StereoRenderBothEyesSeparately>
 <StereoRenderSourceType>0</StereoRenderSourceType>
 <UserName/>
 <ProjectName/>
 <FolderName/>
 <SessionName/>
 <CreationTime/>
 <Status>READY</Status>
 <RecordSpeed>0</RecordSpeed>
 <UsePrefixAndSuffixFromSrc>1</UsePrefixAndSuffixFromSrc>
 <UseCommercialWorkflow>0</UseCommercialWorkflow>
 <AlternateOffset>0</AlternateOffset>
 <ReelInFolder>0</ReelInFolder>
 <ClipInFolder>0</ClipInFolder>
 <AlternateInFolder>1</AlternateInFolder>
 <SrcDirPreserveLevel>0</SrcDirPreserveLevel>
 <SrcDirLevelsMode>0</SrcDirLevelsMode>
 <NumFramesOfHandles>0</NumFramesOfHandles>
 <UseVersionNameForFolder>0</UseVersionNameForFolder>
 <DestSuffix/>
 <RecordInfoName/>
 <VersionIdList/>
 <VersionNameList/>
 <CompletionPercentage>0</CompletionPercentage>
 <RecordSlatePreset>Same as project</RecordSlatePreset>
 <AdditionalOutputFormats/>
 <RecordAudioEnabled>true</RecordAudioEnabled>
 <RecordAudioNumChannels>{CH}</RecordAudioNumChannels>
 <RecordAudioBitDepth>24</RecordAudioBitDepth>
 <CustomClips>0000000000000000</CustomClips>
 <DisplayOrder>-1</DisplayOrder>
 <ForceHighestQualitySizing>0</ForceHighestQualitySizing>
 <ForceHighestQualityDebayerRes>0</ForceHighestQualityDebayerRes>
 <RecordMode>RECORD_MODE_NONE</RecordMode>
 <ExtraInfoMap>
  <Element>
   <DbKey>smpte</DbKey>
   <DbVal>y</DbVal>
  </Element>
  <Element>
   <DbKey>use_cbr</DbKey>
   <DbVal>0</DbVal>
  </Element>
  <Element>
   <DbKey>aud_codec</DbKey>
   <DbVal>lpcm</DbVal>
  </Element>
  <Element>
   <DbKey>subs_enable</DbKey>
   <DbVal>0</DbVal>
  </Element>
  <Element>
   <DbKey>aud_discrete</DbKey>
   <DbVal>0</DbVal>
  </Element>
  <Element>
   <DbKey>imf_profile_level</DbKey>
   <DbVal>0</DbVal>
  </Element>
  <Element>
   <DbKey>immersive_workflow</DbKey>
   <DbVal>0</DbVal>
  </Element>
  <Element>
   <DbKey>network_optimization</DbKey>
   <DbVal>0</DbVal>
  </Element>
  <Element>
   <DbKey>include_spatial_metadata</DbKey>
   <DbVal>0</DbVal>
  </Element>
 </ExtraInfoMap>
 <UseRenderCachedImagesForRecording>false</UseRenderCachedImagesForRecording>
 <TgtSysId>None</TgtSysId>
 <CurSysId/>
 <TimeTakenToRenderInMs>0</TimeTakenToRenderInMs>
 <EstimatedTimeRemainingInMs>0</EstimatedTimeRemainingInMs>
 <ErrorCode>0</ErrorCode>
 <ErrorStr/>
 <ErrorNotified>true</ErrorNotified>
</SyRecordInfo>"""
AUDIO_CODECS = [("自動（.mov 用 Linear PCM、.mp4 用 AAC）", ""), ("Linear PCM", "lpcm"), ("AAC", "aac")]
PRESET_TAG = "預設："
# 進階輸出設定（預設值＝不展開時的行為）
DEFAULT_ADV = {"audio": True, "bits": "24", "acodec": AUDIO_CODECS[0][0], "atrack": ATRACKS[0][0], "netopt": False, "quality": "自動", "bitrate": "",
               "burn": "不燒入", "fixname": True, "w": "", "h": "", "redo": False}
QUALITY = {"自動": 0, "最佳": "Best", "高": "High", "中": "Medium", "低": "Low"}
BURN = {"不燒入": "None", "照專案設定": "Same as project"}


# ── 設定 ─────────────────────────────────────────────
def load_settings():
    try:
        with open(SETTINGS_PATH, encoding="utf-8") as fh:
            return json.load(fh)
    except Exception:
        return {}


def save_settings(s):
    try:
        os.makedirs(os.path.dirname(SETTINGS_PATH), exist_ok=True)
        with open(SETTINGS_PATH, "w", encoding="utf-8") as fh:
            json.dump(s, fh, ensure_ascii=False, indent=1)
    except Exception:
        pass


# ── 自動更新 ─────────────────────────────────────────
def _vt(v):
    """版號比大小用：'1.24' → (1, 24)，'1.24.1' → (1, 24, 1)。"""
    out = []
    for x in str(v).strip().split("."):
        m = re.match(r"\d+", x)
        out.append(int(m.group()) if m else 0)
    return tuple(out)


def fetch_url(url, timeout=4):
    """讀網址（https 或 file://）。用 macOS 內建 curl：Resolve 內建的 Python 不一定有 SSL 憑證。失敗回傳 None。"""
    if not url:
        return None
    try:
        import subprocess
        curl = "/usr/bin/curl" if os.path.exists("/usr/bin/curl") else shutil.which("curl")
        if curl:
            r = subprocess.run([curl, "-fsSL", "--max-time", str(timeout), "--retry", "1", url],
                               capture_output=True, timeout=timeout * 3 + 5)
            return r.stdout if r.returncode == 0 and r.stdout else None
        import urllib.request
        with urllib.request.urlopen(url, timeout=timeout) as fh:
            return fh.read()
    except Exception:
        return None


def check_update(settings, force=False, now=None):
    """查有沒有新版。回傳 (狀態, 資訊)：
    狀態＝"new"（有新版，資訊是 latest.json）、"latest"（已是最新）、"skip"（這版使用者選了略過）、
          "wait"（12 小時內查過）、"offline"（讀不到或內容不對）。force＝手動檢查，不管間隔與略過。"""
    now = time.time() if now is None else now
    if not force and now - float(settings.get("upd_last") or 0) < UPDATE_EVERY:
        return "wait", None
    raw = fetch_url(UPDATE_URL)
    if raw is None:
        return "offline", None
    settings["upd_last"] = now
    try:
        info = json.loads(raw.decode("utf-8"))
        assert isinstance(info, dict) and info.get("version") and info.get("script_url") and \
            re.fullmatch(r"[0-9a-f]{64}", str(info.get("sha256", "")))
    except Exception:
        return "offline", None
    if _vt(info["version"]) <= _vt(VERSION):
        return "latest", info
    if not force and settings.get("upd_skip") == info["version"]:
        return "skip", info
    return "new", info


def _verify_script(data, info):
    """下載的新版要過這些檢查才換上去。回傳問題說明，沒問題回傳空字串。"""
    if hashlib.sha256(data).hexdigest() != info["sha256"]:
        return "檔案和版本資訊對不上（可能下載不完整），沒有更新"
    try:
        text = data.decode("utf-8")
        compile(text, APP_NAME + ".py", "exec")
    except Exception:
        return "新版檔案打不開（格式不對），沒有更新"
    m = re.search(r'^VERSION = "([^"]+)"', text, re.M)
    if not m or m.group(1) != str(info["version"]):
        return "新版檔案的版號和版本資訊不一樣，沒有更新"
    return ""


def _write_atomic(path, data, mode=0o644):
    tmp = path + ".下載中"
    with open(tmp, "wb") as fh:
        fh.write(data)
    os.chmod(tmp, mode)
    os.replace(tmp, path)       # 同一個資料夾內換名：要嘛舊檔、要嘛新檔，不會留下一半


def apply_update(info, log=print, target=None):
    """下載、檢查、換上新版。舊版先備份。回傳 (成功與否, 說明)。"""
    target = target or INSTALL_PATH
    if not os.path.isfile(target):
        return False, "找不到安裝位置的腳本（%s），請用 DMG 安裝" % target
    data = fetch_url(info["script_url"], timeout=30)
    if not data:
        return False, "下載不到新版（請確認網路），沒有更新"
    why = _verify_script(data, info)
    if why:
        return False, why
    try:
        os.makedirs(UPDATE_BACKUP_DIR, exist_ok=True)
        # 1.26：備份檔名用「安裝位置那份」的版號（更新後沒關視窗再更新一次時，記憶體裡的 VERSION 是舊的），
        # 已經有同名備份就不覆蓋
        with open(target, "rb") as fh:
            m = re.search(rb'^VERSION = "([^"]+)"', fh.read(), re.M)
        cur_ver = m.group(1).decode("utf-8", "replace") if m else VERSION
        bak = os.path.join(UPDATE_BACKUP_DIR, "%s_%s.py" % (APP_NAME, _safe(cur_ver) or VERSION))
        if not os.path.exists(bak):
            shutil.copyfile(target, bak)
        _write_atomic(target, data)
    except Exception as e:
        return False, "換檔失敗：%s（原本的版本沒有動）" % e
    note = ""
    if info.get("manual_url") and re.fullmatch(r"[0-9a-f]{64}", str(info.get("manual_sha256", ""))):
        man = fetch_url(info["manual_url"], timeout=30)
        if man and hashlib.sha256(man).hexdigest() == info["manual_sha256"]:
            try:
                os.makedirs(os.path.dirname(MANUAL_PATH), exist_ok=True)
                _write_atomic(MANUAL_PATH, man)
                note = "，說明書也更新了"
            except Exception:
                pass
    log("⬆️ 已更新到 %s（舊版備份在 %s）%s" % (info["version"], bak, note))
    return True, "已更新到 %s%s。請關掉這個視窗，再從 Workspace › Scripts › Utility › %s 重新打開。" % (
        info["version"], note, APP_NAME)


# ── 分析 ─────────────────────────────────────────────
def is_inner(name, parent=""):
    """是不是卡片裡面的內層資料夾（M4ROOT、CLIP、DCIM、100MEDIA…）。
    DCF 形式（3 位數字＋5 個字元）要小心：20260402、001_Acam 這種日期或自訂名稱不能當成內層。"""
    if name.upper() in INNER_EXACT or any(r.match(name) for r in INNER_RE):
        return True
    if DCF_RE.match(name):
        if parent.upper() == "DCIM":
            return True
        return name[0] != "0" and bool(re.search(r"[A-Za-z]", name[3:]))
    return False


def card_parts_of(rel_parts):
    """路徑往上收掉卡內層，剩下最後一層就是卡號。"""
    parts = list(rel_parts)
    while parts and is_inner(parts[-1], parts[-2] if len(parts) > 1 else ""):
        parts.pop()
    return parts


def collapse_volume(src, cp, cache):
    """卡號資料夾裡多一層自己取名的卡片名稱（例：W001/小白的卡/DCIM）→ 卡號是 W001。
    條件：上一層像卡號、這一層不像卡號、這一層是整張卡（有 DCIM／M4ROOT…），而且是卡號資料夾裡唯一的資料夾。"""
    if len(cp) < 2 or CARD_ID_RE.match(cp[-1]) or not CARD_ID_RE.match(cp[-2]):
        return cp
    k = tuple(cp)
    if k not in cache:
        d = os.path.join(src, *cp)
        pd = os.path.dirname(d)
        try:
            subs = {x.upper() for x in os.listdir(d) if os.path.isdir(os.path.join(d, x))}
            sibs = [x for x in os.listdir(pd) if not x.startswith(".") and os.path.isdir(os.path.join(pd, x))]
        except OSError:
            subs, sibs = set(), []
        cache[k] = bool(subs & VOL_MARKS) and len(sibs) == 1
    return cp[:-1] if cache[k] else cp


def resolve_source(path):
    """選到專案資料夾（例：棒球傳奇）時，自動往下找 1_Video_Source / 01_Source_Video。"""
    if not path or SOURCE_DIR_RE.search(os.path.basename(path)):
        return path
    try:
        subs = sorted(d for d in os.listdir(path)
                      if os.path.isdir(os.path.join(path, d)) and SOURCE_DIR_RE.search(d))
    except Exception:
        subs = []
    return os.path.join(path, subs[0]) if subs else path


def skip_dir(name):
    return name.startswith(".") or name.upper() in SKIP_DIRS or bool(NOT_SOURCE_RE.search(name))


def guess_proxy_root(src):
    parent = os.path.dirname(src.rstrip("/"))
    for n in PROXY_NAMES:
        p = os.path.join(parent, n)
        if os.path.isdir(p):
            return p
    return os.path.join(parent, PROXY_NAMES[0])


def top_dates(src):
    try:
        return sorted(d for d in os.listdir(src)
                      if os.path.isdir(os.path.join(src, d)) and not skip_dir(d))
    except Exception:
        return []


def _count_videos(path, limit=5000):
    n = 0
    for _dp, _dn, fn in os.walk(path):
        n += sum(1 for f in fn if not f.startswith(".") and os.path.splitext(f)[1].lower() in VIDEO_EXT)
        if n >= limit:
            break
    return n


def _problem(report, lv, where, msg, n=1):
    report["problems"].append({"lv": lv, "where": where, "msg": msg, "n": n})


def scan(src, dst, dates=None):
    """回傳 cards：[{key, parts, clips:[path], size, proxy_dir, done}]（依卡號路徑排序）。
    每一個沒被納入的影片與有問題的大檔都記在 LAST_SCAN["problems"]，不會安靜略過。"""
    report = {"problems": [], "seen": 0, "used": 0, "skipped_proxy_dirs": 0, "skipped_proxy_files": 0}
    LAST_SCAN.clear()
    LAST_SCAN.update(report)
    LAST_SCAN["dates_filtered"] = bool(dates)   # 1.32：只分析部分日期時，整理不猜「沒有日期層」的舊位置（可能是別天的）
    report = LAST_SCAN
    cards, has_inner, maybe = {}, set(), Counter()
    vol_cache = {}
    now = time.time()
    dst_key = _pkey(os.path.realpath(dst)) if dst else ""   # 小檔資料夾放在大檔資料夾裡時要略過

    def on_error(e):   # os.walk 預設會安靜跳過讀不到的資料夾
        _problem(report, "warn", os.path.relpath(getattr(e, "filename", "") or src, src),
                 "資料夾讀不到（權限或硬碟問題），裡面的素材沒有分析")

    for dirpath, dirnames, filenames in os.walk(src, onerror=on_error):
        rel = os.path.relpath(dirpath, src)
        parts = [] if rel == "." else rel.split(os.sep)
        if not parts and dates:
            dirnames[:] = [d for d in dirnames if d in dates]
        keep = []
        for d in sorted(dirnames):
            full = os.path.join(dirpath, d)
            where = "/".join(parts + [d])
            if d.startswith("."):
                continue
            if os.path.islink(full):
                _problem(report, "warn", where, "這是捷徑（symlink）資料夾，沒有分析裡面的素材")
                continue
            if d.upper() in SKIP_DIRS or PROXY_DIR_RE.search(d) or (dst_key and _pkey(os.path.realpath(full)) == dst_key):
                n = _count_videos(full)
                if dst_key and _pkey(os.path.realpath(full)) == dst_key:
                    # 1.25：小檔資料夾不能放在大檔資料夾裡面（執行、整理都會擋下），分析時也要說清楚
                    why = looks_like_source(full)
                    _problem(report, "warn", where,
                             "小檔資料夾選在大檔資料夾裡面，不能這樣放（執行與整理都會擋下）%s，裡面 %d 支影片沒有分析。"
                             "請把小檔資料夾選在大檔資料夾外面（例如和大檔資料夾並排）" % (
                                 "；而且它看起來是大檔（%s）" % why if why else "", n), max(n, 1))
                report["skipped_proxy_dirs"] += 1
                report["skipped_proxy_files"] += n
                continue
            if NOT_SOURCE_RE.search(d):
                n = _count_videos(full)
                if n:
                    _problem(report, "warn", where,
                             "資料夾名稱看起來不是大檔，已略過，但裡面有 %d 支影片（是大檔的話請改資料夾名稱，或直接選它當大檔資料夾）" % n, n)
                continue
            keep.append(d)
        dirnames[:] = keep
        cp = collapse_volume(src, card_parts_of(parts), vol_cache)
        key = "/".join(cp) if cp else "(根目錄)"
        if any(is_inner(d, parts[-1] if parts else "") for d in keep) and parts:
            has_inner.add(key)
        n_dng = sum(f.lower().endswith(".dng") for f in filenames)
        for f in filenames:
            if not f.startswith("."):
                e = os.path.splitext(f)[1].lower()
                if e == ".dng" and n_dng < DNG_SEQ_MIN:
                    continue   # 少量 .dng 是照片（空拍機、手機），不是影片
                if e in MAYBE_VIDEO_EXT:
                    maybe[e] += 1
                elif e == ".rsv":
                    _problem(report, "warn", "/".join(parts + [f]), "錄影中斷留下的暫存檔（.RSV），沒有納入；這支沒有正常結束，可用 Sony Catalyst Browse 修復後再分析")
        vids = sorted(f for f in filenames if not f.startswith(".")
                      and os.path.splitext(f)[1].lower() in VIDEO_EXT)
        if not vids:
            continue
        c = cards.setdefault(key, {"key": key, "parts": cp, "clips": [], "size": 0, "dirs": {},
                                   "proxy_dir": proxy_dir_for(dst, cp)})
        for f in vids:
            p = os.path.join(dirpath, f)
            where = "/".join(parts + [f])
            report["seen"] += 1
            try:
                st = os.stat(p)
                sz, mt = st.st_size, st.st_mtime
            except OSError:
                c.setdefault("skipped", []).append(p)
                _problem(report, "warn", where, "檔案讀不到（權限或硬碟問題），沒有納入")
                continue
            if BAD_NAME_RE.search(f):
                c.setdefault("skipped", []).append(p)
                _problem(report, "warn", where, "錄影中斷留下的暫存檔（.RSV），沒有納入；這支沒有正常結束，可用 Sony Catalyst Browse 修復後再分析")
                continue
            if sz < MIN_SIZE:
                c.setdefault("skipped", []).append(p)
                _problem(report, "warn", where, "空檔，沒有納入" if sz == 0 else "小於 1MB 的壞檔，沒有納入")
                continue
            if os.path.splitext(f)[1].lower() in (".mov", ".mp4"):
                why = file_complete(p)
                if why:
                    _problem(report, "warn", where, "大檔可能不完整：%s。仍會嘗試匯入" % why)
            if now - mt < RECENT_SEC:
                _problem(report, "warn", where, "剛剛才寫入，可能還在拷貝中")
            c["clips"].append(p)
            c["dirs"][p] = parts
            c["size"] += sz
    # 同一張卡裡有同名素材（例：DCIM/100MEDIA 與 101MEDIA 都有 DJI_0001）→ 依內層資料夾拆成不同卡，避免小檔互相覆蓋
    for key in list(cards):
        c = cards[key]
        stems = Counter(os.path.splitext(os.path.basename(p))[0].lower() for p in c["clips"])
        if not any(v > 1 for v in stems.values()):
            continue
        groups = {}
        for p in c["clips"]:
            tail = [t for t in c["dirs"][p][len(c["parts"]):] if t.upper() not in INNER_EXACT]
            groups.setdefault("_".join(tail), []).append(p)
        if len(groups) < 2:
            dup = sorted(k for k, v in stems.items() if v > 1)
            _problem(report, "warn", key, "同一個資料夾有同名的影片（%s），小檔會互相覆蓋，執行時會擋下"
                     % "、".join(dup[:5]), len(dup))
            continue
        del cards[key]
        base = c["parts"]
        for label, clips in groups.items():
            parts2 = (base[:-1] + [base[-1] + ("_" + label if label else "")]) if base else ([label] if label else [])
            k2 = "/".join(parts2) if parts2 else "(根目錄)"
            c2 = cards.setdefault(k2, {"key": k2, "parts": parts2, "clips": [], "size": 0, "dirs": {},
                                       "proxy_dir": proxy_dir_for(dst, parts2)})
            for p in clips:
                c2["clips"].append(p)
                c2["dirs"][p] = c["dirs"][p]
                c2["size"] += os.path.getsize(p)
            st2 = Counter(os.path.splitext(os.path.basename(p))[0].lower() for p in c2["clips"])
            dup2 = sorted(k for k, v in st2.items() if v > 1)
            if dup2:
                _problem(report, "warn", k2, "同一個資料夾有同名的影片（%s），小檔會互相覆蓋，執行時會擋下"
                         % "、".join(dup2[:5]), len(dup2))
        _problem(report, "warn", key, "卡內不同子資料夾有同名素材，已自動拆成 %d 個卡號（%s），避免小檔互相覆蓋"
                 % (len(groups), "、".join(sorted(g or "（卡號層）" for g in groups))), len(groups))
    for key, c in cards.items():
        if not c["clips"]:
            _problem(report, "warn", key, "整張卡沒有可用的影片（%d 支都有問題）" % len(c.get("skipped") or []))
    photo_only = []
    for key in sorted(has_inner):
        if not any(k == key or k.startswith(key + "/") or k.startswith(key + "_") for k in cards):
            n_photo = 0
            for dp, _dn, fn in os.walk(os.path.join(src, key)):
                n_photo += sum(os.path.splitext(f)[1].lower() in PHOTO_EXT for f in fn)
                if n_photo > 0:
                    break
            if n_photo:
                photo_only.append(key)   # 只有照片：不是問題，只在總結裡帶過
            else:
                _problem(report, "warn", key, "卡片資料夾裡沒有任何影片（可能沒拷完）")
    report["photo_only"] = photo_only
    for e, n in sorted(maybe.items()):
        _problem(report, "warn", "（整個大檔資料夾）", ("有 %d 個 %s 檔，這個工具不會處理這種格式" % (n, e)) + ("（可能是 CinemaDNG 影片序列）" if e == ".dng" else ""), n)
    out = [cards[k] for k in sorted(cards) if cards[k]["clips"]]
    for c in out:
        c["clips"].sort()
        c["done"] = count_done(c)
    report["used"] = sum(len(c["clips"]) for c in out)
    return out


def scan_report_lines(max_lines=60):
    """把最近一次分析的核對結果整理成文字（給記錄區和警示視窗用）。回傳 (總結, [警示…])。"""
    r = LAST_SCAN
    probs = [x for x in r.get("problems", []) if x["lv"] == "warn"]
    head = "核對：找到影片 %d 支，納入 %d 支" % (r.get("seen", 0), r.get("used", 0))
    if r.get("seen", 0) != r.get("used", 0):
        head += "，沒納入 %d 支" % (r.get("seen", 0) - r.get("used", 0))
    if r.get("skipped_proxy_dirs"):
        head += "｜略過機內小檔／縮圖／小檔資料夾 %d 個（%d 支）" % (r["skipped_proxy_dirs"], r.get("skipped_proxy_files", 0))
    if r.get("photo_only"):
        head += "｜只有照片的資料夾 %d 個（%s），略過" % (len(r["photo_only"]), "、".join(r["photo_only"][:3]) + ("…" if len(r["photo_only"]) > 3 else ""))
    lines = ["%s：%s" % (x["where"], x["msg"]) for x in probs]
    if len(lines) > max_lines:
        lines = lines[:max_lines] + ["…還有 %d 項" % (len(probs) - max_lines)]
    return head, lines


# 小檔輸出資料夾的分層設定（只影響硬碟上的小檔資料夾，不影響 Media Pool 與 timeline）
DEFAULT_LAYOUT = {
    "date": {"on": True, "pat": "{name}", "find": "", "rep": ""},
    "cam": {"on": True, "pat": "{name}", "find": "", "rep": "", "merge": False},
    "card": {"on": True, "pat": "{name}", "find": "", "rep": ""},
}
LAYOUT = json.loads(json.dumps(DEFAULT_LAYOUT))


# 改名與分類規則（1.20）。預設全部關閉＝和以前完全一樣。
# 套用在小檔資料夾每一層的名稱，以及（可選）timeline 名稱與分類夾。大檔永遠不動。
ORDERS = [("日期／機器／卡號", "date"), ("機器／日期／卡號", "cam")]
SPACES = [("保留空格", None), ("去掉空格", ""), ("空格改成底線", "_")]
DEFAULT_NAMING = {"rules": "", "date_digits": False, "space": SPACES[0][0], "order": ORDERS[0][0], "tl": True}
NAMING = dict(DEFAULT_NAMING)
ROLE_WORDS = {"日期": "date", "機器": "cam", "機位": "cam", "相機": "cam", "卡號": "card", "卡": "card"}
ROLE_LABEL = {"date": "日期", "cam": "機器", "card": "卡號"}
_RULE_ROLE_RE = re.compile(r"^(日期|機器|機位|相機|卡號|卡)\s*[:：]\s*")
_RULE_WHOLE_RE = re.compile(r"\s*(?:→|->|=>|＝>)\s*")
_RULES_CACHE = {}
_G = object()   # 參數預設值：代表「用目前的全域設定」


def _safe(n):
    n = re.sub(r'[/:\\]', "_", n).strip().strip(".")
    return n


def _unquote(t):
    t = t.strip()
    if len(t) >= 2 and t[0] == t[-1] == '"':
        return t[1:-1]
    return t


def parse_rules(text):
    """改名規則，一行一條。回傳 ([(層 或 None, 整個名稱才改, 舊, 新)], [看不懂的行])。
    　A cam -> Acam　　　整個名稱是「A cam」的資料夾，改成「Acam」（不分大小寫）
    　cam = Cam　　　　　名稱裡所有的「cam」換成「Cam」（大小寫要一樣；= 後面留空＝刪掉）
    　機器: Sony =　　　　前面加「日期:」「機器:」「卡號:」只改那一層
    # 開頭的行不算；要比對前後空格時用雙引號包起來（" " = _）。"""
    text = text or ""
    if text in _RULES_CACHE:
        return _RULES_CACHE[text]
    rules, bad = [], []
    for raw in text.splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        role = None
        m = _RULE_ROLE_RE.match(line)
        if m:
            role = ROLE_WORDS[m.group(1)]
            line = line[m.end():]
        mw = _RULE_WHOLE_RE.search(line)
        if mw:
            old, new = _unquote(line[:mw.start()]), _unquote(line[mw.end():])
            if not old or not _safe(new):
                bad.append(raw.strip())
                continue
            whole = True
        else:
            cut = min([i for i in (line.find("="), line.find("＝")) if i >= 0] or [-1])
            if cut < 0:
                bad.append(raw.strip())
                continue
            old, new = _unquote(line[:cut]), _unquote(line[cut + 1:])
            if not old:
                bad.append(raw.strip())
                continue
            whole = False
        old, new = unicodedata.normalize("NFC", old), unicodedata.normalize("NFC", new)
        if old == new:
            continue   # 改成一樣的名稱＝沒有這條規則
        rules.append((role, whole, old, new))
    if len(_RULES_CACHE) > 200:
        _RULES_CACHE.clear()
    _RULES_CACHE[text] = (rules, bad)
    return rules, bad


def naming_active(naming):
    """有沒有任何會改到名稱的規則（分層順序另外算）。"""
    if not naming:
        return False
    return (bool(parse_rules(naming.get("rules"))[0]) or bool(naming.get("date_digits"))
            or dict(SPACES).get(naming.get("space")) is not None)


def naming_changes_layout(naming):
    return naming_active(naming) or bool(naming and dict(ORDERS).get(naming.get("order")) == "cam")


def apply_naming(name, role, naming):
    """把改名規則套到某一層的名稱。role＝date／cam／card。沒有規則時原樣回傳。"""
    if not name or not naming_active(naming):
        return name
    rules = parse_rules(naming.get("rules"))[0]
    nfc = unicodedata.normalize("NFC", name)
    for r, whole, old, new in rules:      # 整個名稱一樣：直接改成指定的名稱，後面的規則不再動它
        if whole and r in (None, role) and nfc.lower() == old.lower():
            return _safe(new) or name
    n = name
    for r, whole, old, new in rules:
        if not whole and r in (None, role):
            cur = unicodedata.normalize("NFC", n)
            if old in cur:           # 名稱裡有就換：大小寫要一樣，避免「A =」把 cam 的 a 也換掉
                n = cur.replace(old, new)
    if role == "date" and naming.get("date_digits"):
        m = DATE_RE.match(n)
        if m:
            n = m.group(1)
    sp = dict(SPACES).get(naming.get("space"))
    if sp is not None:
        n = re.sub(r"[ \t\u3000]+", sp, n.strip())
    return _safe(n) or name


def rename_layer(name, cfg):
    n = name
    if cfg.get("find"):
        n = n.replace(cfg["find"], cfg.get("rep", ""))
    pat = cfg.get("pat") or "{name}"
    n = pat.replace("{name}", n) if "{name}" in pat else pat
    n = _safe(n)
    return n or _safe(name)


def split_roles(parts):
    """大檔路徑 → (日期, [機器…], 卡號)。只有一層時當作卡號。"""
    if not parts:
        return None, [], None
    if len(parts) == 1:
        return None, [], parts[0]
    if not DATE_RE.match(parts[0]):  # 大檔資料夾選到某一天時，第一層就是機器
        return None, list(parts[:-1]), parts[-1]
    return parts[0], list(parts[1:-1]), parts[-1]


def proxy_rel(parts, layout=None, naming=_G):
    """這張卡的小檔資料夾（相對於小檔資料夾根目錄的各層名稱）。naming=None＝不套改名規則（以前的位置）。"""
    L = layout or LAYOUT
    N = NAMING if naming is _G else naming
    date, cams, card = split_roles(parts)
    d_out, c_out, k_out = [], [], []
    if date and L["date"]["on"]:
        d_out = [rename_layer(apply_naming(date, "date", N), L["date"])]
    if cams and L["cam"]["on"]:
        cs = [apply_naming(c, "cam", N) for c in cams]
        if L["cam"].get("merge"):
            c_out = [rename_layer("_".join(cs), L["cam"])]
        else:
            c_out = [rename_layer(c, L["cam"]) for c in cs]
    if card and L["card"]["on"]:
        k_out = [rename_layer(apply_naming(card, "card", N), L["card"])]
    if N and dict(ORDERS).get(N.get("order")) == "cam":
        return c_out + d_out + k_out
    return d_out + c_out + k_out


def proxy_dir_for(dst, parts):
    if not dst:
        return None
    rel = proxy_rel(parts)
    return os.path.join(dst, *rel) if rel else dst


DEFAULT_TL_LAYOUT = {"date": {"on": True}, "cam": {"on": True, "merge": False}, "card": {"on": True}}
TL_LAYOUT = json.loads(json.dumps(DEFAULT_TL_LAYOUT))


class TLGroup(tuple):
    """(timeline 名稱, 分類夾層級, [cards])。另外帶 gid：這一組的固定代號（只看大檔路徑與分組方式，不受改名規則影響）。"""
    gid = ""


def timeline_groups(cards, tl_layout=None, naming=_G):
    """Timeline 分組（跟小檔資料夾一樣用勾選）：最深一個勾選的層＝一條 timeline，上面勾選的層＝分類夾。
    回傳 [(timeline 名稱, 分類夾層級, [cards])]。naming=None＝不套改名規則（原本的名稱）。
    分組方式只看大檔路徑，改名規則只影響名稱，不會改變哪些卡在同一條。"""
    L = tl_layout or TL_LAYOUT
    N = NAMING if naming is _G else naming
    if not (N and N.get("tl", True)):
        N = None
    cam_first = bool(N and dict(ORDERS).get(N.get("order")) == "cam")
    order, groups = [], {}
    for c in cards:
        date, cams, card = split_roles(c["parts"])
        if L["card"]["on"] or not ((L["cam"]["on"] and cams) or (L["date"]["on"] and date)):
            unit = "card"
        elif L["cam"]["on"] and cams:
            unit = "cam"
        else:
            unit = "date"
        has_card = unit == "card" and bool(card)   # 影片直接放在大檔資料夾最上層時沒有卡號層
        key = ([date] if date else []) + (cams if unit in ("cam", "card") else []) + ([card] if has_card else [])
        cams_r = [apply_naming(x, "cam", N) for x in cams]
        cams_name = ["_".join(cams_r)] if (cams and L["cam"].get("merge")) else cams_r
        name_parts = (([date] if date else []) + (cams_name if unit in ("cam", "card") else [])
                      + ([apply_naming(card, "card", N)] if has_card else []))
        date_r = apply_naming(date, "date", N) if date else ""
        if N and date and date_r != date:
            # 1.26：日期層也照改名規則（以前分類夾改了、timeline 名稱還是原本的日期）。
            # 改完開頭還是日期數字的，照舊只用數字；改成別的名稱（例：Day1）就用改好的名稱。
            m = DATE_RE.match(date_r)
            name = "_".join([m.group(1) if m else date_r] + name_parts[1:])
        else:
            name = timeline_name(c, name_parts)
        # 撞名時退回的完整名稱也要套改名規則（1.26）
        named_key = (([date_r] if date else []) + (cams_r if unit in ("cam", "card") else [])
                     + ([apply_naming(card, "card", N)] if has_card else []))
        date_bin = [apply_naming(date, "date", N)] if (date and L["date"]["on"] and unit != "date") else []
        cam_bins = list(cams_name) if (cams and L["cam"]["on"] and unit == "card") else []
        bins = (cam_bins + date_bin) if cam_first else (date_bin + cam_bins)
        k = "/".join(key)
        if k not in groups:
            groups[k] = (name, bins, [], unit, named_key)
            order.append(k)
        groups[k][2].append(c)
    used = Counter(groups[k][0] for k in order)
    out = []
    for k in order:
        name, bins, gcards, unit, key = groups[k]
        if used[name] > 1 and key:
            # 兩組算出同一個名稱（例：20260402_A組 和 20260402_B組 底下都有 Acam/A001）。
            # 同名會共用一條 timeline，兩張卡的小檔會輸出到彼此的資料夾，所以改用完整的大檔路徑當名稱。
            name = "_".join(key)
        grp = TLGroup((name, bins, gcards))
        grp.gid = unit + ":" + k
        out.append(grp)
    again = Counter(g[0] for g in out)
    dup = [i for i, grp in enumerate(out) if again[grp[0]] > 1]
    if dup:
        # 用完整路徑還是同名（例：A_B/C 和 A/B_C）：加上由這一組的代號算出來的 4 碼，每次執行都一樣。
        # 1.25：加碼後再檢查一次；還撞名（和別組原本的名稱、或兩組的 4 碼剛好一樣）就加長到 8、12…碼。
        taken = Counter(out[i][0] for i in range(len(out)) if i not in dup)
        for width in (4, 8, 12, 16, 40):
            names = {}
            for i in dup:
                code = hashlib.sha1(out[i].gid.encode("utf-8")).hexdigest()[:width]
                names[i] = out[i][0] + "_" + code
            cnt = Counter(names.values())
            if width == 40 or all(cnt[n] == 1 and not taken[n] for n in names.values()):
                break
        for i in dup:
            g2 = TLGroup((names[i], out[i][1], out[i][2]))
            g2.gid = out[i].gid
            out[i] = g2
    return out


def preview_timelines(cards, tl_layout=None, max_lines=400):
    """把 timeline 會放的分類夾與名稱畫成樹。"""
    tree = {}
    groups = timeline_groups(cards, tl_layout)
    for name, bin_parts, gcards in groups:
        node = tree
        for part in bin_parts:
            node = node.setdefault(part, {"_k": {}, "_t": 0})
            node["_t"] += 1
            node = node["_k"]
        n = sum(len(c["clips"]) for c in gcards)
        info = "（%d 支）" % n if len(gcards) == 1 else "（%d 張卡、%d 支）" % (len(gcards), n)
        node.setdefault("\x00" + name, info)
    lines = ["%s/（%d 條 timeline）" % (TL_BIN, len(groups))]

    def walk(node, prefix):
        keys = sorted(node, key=lambda k: (k.startswith("\x00"), k))
        for i, k in enumerate(keys):
            last = i == len(keys) - 1
            mark = "└" if last else "├"
            if k.startswith("\x00"):
                lines.append("%s%s 🎞 %s %s" % (prefix, mark, k[1:], node[k]))
            else:
                lines.append("%s%s %s/（%d 條）" % (prefix, mark, k, node[k]["_t"]))
                walk(node[k]["_k"], prefix + ("　　" if last else "│　"))
            if len(lines) >= max_lines:
                return

    walk(tree, "")
    if len(lines) >= max_lines:
        lines.append("…（只顯示前 %d 行）" % max_lines)
    return "\n".join(lines)


def preview_tree(cards, root_name, max_lines=400):
    """把目前分層結果畫成資料夾樹（文字），每層標出幾張卡、幾支片。"""
    tree = {}
    for c in cards:
        node = tree
        for part in proxy_rel(c["parts"]):
            node = node.setdefault(part, {"_n": 0, "_c": 0, "_k": {}})
            node["_n"] += len(c["clips"])
            node["_c"] += 1
            node = node["_k"]
    total = sum(len(c["clips"]) for c in cards)
    lines = ["%s/（%d 張卡、%d 支）" % (root_name, len(cards), total)]

    def walk(node, prefix):
        keys = sorted(node)
        for i, k in enumerate(keys):
            last = i == len(keys) - 1
            v = node[k]
            info = "（%d 支）" % v["_n"] if v["_c"] == 1 else "（%d 張卡、%d 支）" % (v["_c"], v["_n"])
            lines.append("%s%s %s/%s" % (prefix, "└" if last else "├", k, info))
            if len(lines) >= max_lines:
                return
            walk(v["_k"], prefix + ("　　" if last else "│　"))
            if len(lines) >= max_lines:
                return

    walk(tree, "")
    if len(lines) >= max_lines:
        lines.append("…（只顯示前 %d 行）" % max_lines)
    return "\n".join(lines)


def proxy_conflicts(cards):
    """輸出到同一個資料夾的同名檔（會互相覆蓋）：不同卡之間、或同一張卡裡面。"""
    seen, bad = {}, []
    for c in cards:
        d = "/".join(proxy_rel(c["parts"]))
        dk = unicodedata.normalize("NFC", d).lower()   # macOS 磁碟不分大小寫，Acam 和 acam 是同一個資料夾
        for p in c["clips"]:
            k = (dk, _stem_key(p))
            if k in seen:   # 不同卡同名，或同一張卡裡同名（原檔名輸出時都會互相覆蓋）
                bad.append("%s/%s（%s ↔ %s）" % (d or ".", os.path.basename(p), seen[k], c["key"]))
            seen.setdefault(k, c["key"])
    return bad


def set_proxy_root(cards, dst):
    for c in cards:
        c["proxy_dir"] = proxy_dir_for(dst, c["parts"])
        c["done"] = count_done(c)


def count_done(card):
    """清單「已有小檔」欄：檔名和大檔完全相同、是影片檔、不是空檔的才算（這裡不讀檔頭，要快）。"""
    files = proxy_index(card.get("proxy_dir"))
    n = 0
    for p in card["clips"]:
        fp = files.get(_stem_key(p))
        try:
            if fp and os.path.getsize(fp) > 0:
                n += 1
        except OSError:
            pass
    return n


def proxy_problem(path):
    """這個小檔能不能算數。可以回傳 None；不行回傳原因（空檔、輸出中斷留下的半成品…）。"""
    try:
        if os.path.getsize(path) == 0:
            return "檔案是空的"
    except OSError as e:
        return "讀不到（%s）" % e
    if os.path.splitext(path)[1].lower() in (".mov", ".mp4", ".m4v"):
        return file_complete(path)
    return None


def proxy_state(card, frames=None):
    """回傳 (還沒有小檔的大檔, [(大檔, 小檔, 原因)])：第二個是有小檔但不能用的（空檔、不完整、比大檔短）。
    小檔檔名＝原檔名，或原檔名後面接 Resolve 的 8 位數字後綴。資料夾不算小檔。
    frames＝{大檔路徑鍵: Resolve 讀到的大檔影格數}。有給的話，小檔比大檔短也算不能用：
    在 Deliver 取消輸出時，Resolve 會把輸出到一半的檔收尾成可以正常播放的檔，光看檔案結構看不出來。"""
    files = proxy_index(card.get("proxy_dir"))
    keys = {_stem_key(p) for p in card["clips"]}
    missing, broken = [], []
    for p in card["clips"]:
        fp = find_proxy(_stem_key(p), files, keys)
        if not fp:
            missing.append(p)
            continue
        why = proxy_problem(fp)
        if not why and frames:
            want = frames.get(_pkey(p)) or 0
            got = file_frames(fp)[0] if want else None
            if got and got < want:
                why = "比大檔短（%d／%d 格，輸出可能被取消過）" % (got, want)
        if why:
            broken.append((p, fp, why))
    return missing, broken


def missing_proxies(card):
    """這張卡還要輸出的大檔：沒有小檔的，加上小檔是空檔或不完整的。"""
    missing, broken = proxy_state(card)
    return missing + [b[0] for b in broken]


def camera_key(card):
    return card["parts"][-2] if len(card["parts"]) >= 2 else ""


# ── 改名／整理：已建好的小檔資料夾照新規則搬過去 ─────────────
def naming_merges(cards):
    """改名規則讓原本不同資料夾的卡放進同一個資料夾（例：20260706_彩排 和 20260706_正式 都改成 20260706）。
    不同卡的小檔混在一起之後分不出來，所以會擋下。回傳「新資料夾（原本的幾個資料夾）」清單。
    只看改名造成的合併；主視窗分層（例如關掉卡號層）本來就會合併，不算。"""
    by_new = {}
    for c in cards:
        new = unicodedata.normalize("NFC", "/".join(proxy_rel(c["parts"]))).lower()
        by_new.setdefault(new, (("/".join(proxy_rel(c["parts"])) or "（小檔資料夾最上層）"), set()))[1].add(
            "/".join(proxy_rel(c["parts"], naming=None)))
    return sorted("%s（原本是 %s）" % (shown, "、".join(sorted(v))) for shown, v in by_new.values() if len(v) > 1)


def layer_names(cards):
    """目前分析到的每一層名稱（給「列出目前的資料夾名稱」用）：[(層, 名稱)]，照日期、機器、卡號排。"""
    seen, out = set(), {"date": [], "cam": [], "card": []}
    for c in cards:
        date, cams, card = split_roles(c["parts"])
        for role, names in (("date", [date] if date else []), ("cam", cams), ("card", [card] if card else [])):
            for n in names:
                if (role, n) not in seen:
                    seen.add((role, n))
                    out[role].append(n)
    return [(r, n) for r in ("date", "cam", "card") for n in out[r]]


def placed_key(src, card):
    return _pkey(src or "") + "|" + card["key"]


def remember_places(settings, src, dst, cards, skip=()):
    """記下每張卡的小檔資料夾目前在哪裡。之後改了規則，才知道要從哪裡搬。"""
    if not dst:
        return
    book = settings.setdefault("placed", {}).setdefault(_pkey(os.path.realpath(dst)), {})
    for c in cards:
        d = c.get("proxy_dir")
        if d and os.path.isdir(d) and c["key"] not in skip:
            book[placed_key(src, c)] = os.path.relpath(d, dst)


def _under(real, root_real):
    """real 是不是 root_real 本身或在它裡面（兩個都要是實際路徑）。"""
    return real == root_real or real.startswith(root_real.rstrip(os.sep) + os.sep)


def looks_like_source(path, max_dirs=2000):
    """1.25：這個資料夾看起來是不是大檔（相機卡）的一部分：名稱是日期（20261207、261207_…），
    或裡面幾層內有相機卡的內層資料夾（M4ROOT、DCIM、PRIVATE、CLIP…）。小檔資料夾裡只會有到卡號層的資料夾，不會有這些。
    回傳看到的證據（字串）；看起來不是大檔回傳空字串。"""
    if not path or not os.path.isdir(path):
        return ""
    base = os.path.basename(os.path.normpath(path))
    if DATE_RE.match(base) and not re.search(r"(?i)proxy|小檔", base):
        return "名稱是日期（%s）" % base
    n = 0
    root_depth = os.path.normpath(path).count(os.sep)
    for dirpath, dirnames, _files in os.walk(path):
        for d in dirnames:
            if is_inner(d, os.path.basename(dirpath)) and not d.startswith("."):
                return "裡面有相機卡的資料夾（%s）" % os.path.relpath(os.path.join(dirpath, d), path)
        n += 1
        if n >= max_dirs:
            break
        if dirpath.count(os.sep) - root_depth >= 4:
            dirnames[:] = []
    return ""


def proxy_in_source(cards, src, dst):
    """小檔會被放進大檔資料夾裡面的卡（key）。
    1.25（Sigma 決定）：小檔資料夾不能放在大檔資料夾裡面，也不能和它同一個。只要小檔資料夾在大檔資料夾裡（包括
    5_Daily_Proxy 這類子資料夾），整批擋下。另外，改名後任何一張卡的小檔位置落在大檔資料夾裡也擋下。"""
    if not src or not dst:
        return []
    src_k, dst_k = _pkey(os.path.realpath(src)), _pkey(os.path.realpath(dst))
    if _under(dst_k, src_k):
        return [c["key"] for c in cards]
    return [c["key"] for c in cards
            if c.get("proxy_dir") and _under(_pkey(os.path.realpath(c["proxy_dir"])), src_k)]


def _same_dir(a, b):
    try:
        return os.path.samefile(a, b)
    except OSError:
        return _pkey(a) == _pkey(b)


_RENAMEX = []   # [函式或 None]：macOS 的 renamex_np，第一次用時才載入


def _rename_excl(a, b):
    """1.25：搬檔／改名，但目的地已經有檔案就失敗（FileExistsError），不覆蓋。
    以前是「先看有沒有同名、再改名」，兩步之間被放進同名檔時 macOS 的 rename 會直接蓋掉。
    macOS 用 renamex_np(RENAME_EXCL) 一步完成；其他系統用 os.link＋os.unlink（link 遇到同名會失敗）。"""
    if not _RENAMEX:
        fn = None
        if sys.platform == "darwin":
            try:
                import ctypes
                libc = ctypes.CDLL("/usr/lib/libSystem.B.dylib", use_errno=True)
                fn = libc.renamex_np
                fn.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint]
                fn.restype = ctypes.c_int
            except Exception:
                fn = None
        _RENAMEX.append(fn)
    fn = _RENAMEX[0]
    if fn is not None:
        import ctypes
        if fn(os.fsencode(a), os.fsencode(b), 0x00000004) == 0:   # RENAME_EXCL
            return
        err = ctypes.get_errno()
        if err == 17:   # EEXIST
            raise FileExistsError(err, "目的地已經有同名的檔案", b)
        if err not in (45, 78, 22):   # ENOTSUP／ENOSYS／EINVAL（這顆硬碟不支援）以外的錯誤照實回報
            raise OSError(err, os.strerror(err), a)
    if os.path.lexists(b):
        raise FileExistsError(17, "目的地已經有同名的檔案", b)
    if os.path.isfile(a) and not os.path.islink(a):
        try:
            os.link(a, b)            # 同名時會失敗，不會覆蓋
        except FileExistsError:
            raise
        except OSError:
            pass                     # 這顆硬碟不支援硬連結（例：exFAT、部分 NAS）：退回一般改名
        else:
            os.unlink(a)
            return
    os.rename(a, b)


# 1.29：舊位置的記錄只存在當初那台電腦。換電腦、設定被清掉、或大檔資料夾選法不同時找不到記錄，
# 就把「日期／機器／卡號」各層開或關的每一種分法都當成可能的舊位置（只搬檔名對得上這張卡大檔的小檔）。
_ALL_LAYOUTS = tuple(
    {"date": {"on": d, "pat": "{name}", "find": "", "rep": ""},
     "cam": {"on": m, "pat": "{name}", "find": "", "rep": "", "merge": mg},
     "card": {"on": k, "pat": "{name}", "find": "", "rep": ""}}
    for d in (True, False) for m in (True, False) for mg in ((False, True) if m else (False,)) for k in (True, False))


GUESS = "guess"   # 1.32：plan_reorg 用「各種分法」猜出來的舊位置（不是記錄、也不是現在／預設分層）


def layout_not_default(lay):
    """1.30 防呆：小檔分層和預設（日期 › 機器 › 卡號，各自一層）不同的地方，回傳說明文字。"""
    out = []
    if not lay["date"].get("on"):
        out.append("沒有分日期")
    if not lay["cam"].get("on"):
        out.append("沒有分機器")
    elif lay["cam"].get("merge"):
        out.append("機器合成一層")
    if not lay["card"].get("on"):
        out.append("沒有分卡號")
    return out


def plan_reorg(cards, dst, src="", placed=None):
    """已建好的小檔資料夾，照目前的改名／分層設定該搬到哪裡。只規劃，不動任何檔案。
    舊位置怎麼找：先看上次記下的位置，再看「不套改名規則」時的位置（1.19 以前建的都在那裡）。
    只搬認得出是這張卡的小檔（檔名對得上這張卡的大檔）；其他檔案留在原地。大檔絕對不搬。
    回傳 (moves, notes, unsettled)：
      moves＝[{card, new, files:[(來源, 目的)], from:[舊資料夾]}]
      notes＝要提醒的事；unsettled＝舊位置還有東西沒處理的卡（key）。"""
    moves, notes, unsettled = [], [], set()
    if not dst or not os.path.isdir(dst):
        return moves, notes, unsettled
    dst_real = os.path.realpath(dst)
    src_real = os.path.realpath(src) if src else ""
    if src_real and _pkey(src_real) == _pkey(dst_real):
        return moves, ["小檔資料夾和大檔資料夾是同一個，不能整理（避免動到大檔）"], unsettled
    src_in_dst = bool(src_real) and _under(_pkey(src_real), _pkey(dst_real))   # 大檔資料夾放在小檔資料夾裡面
    in_source = set(proxy_in_source(cards, src, dst))
    book = (placed or {}).get(_pkey(dst_real), {})
    sources = {_pkey(p) for c in cards for p in c["clips"]}
    dst_in_src = bool(src_real) and _pkey(src_real) != _pkey(dst_real) and _under(_pkey(dst_real), _pkey(src_real))

    def is_source(fp):
        """這個檔是不是大檔（或指到大檔資料夾裡的捷徑）。是的話絕對不搬。"""
        fr = os.path.realpath(fp)
        if _pkey(fp) in sources or _pkey(fr) in sources or not _under(fr, dst_real):
            return True
        return bool(src_real) and not dst_in_src and _under(_pkey(fr), _pkey(src_real))

    def allowed(d):
        r = os.path.realpath(d)
        if not _under(r, dst_real):
            return False            # 一定要在小檔資料夾裡面
        if src_in_dst and _under(_pkey(r), _pkey(src_real)):
            return False            # 不能在大檔資料夾裡面
        return True

    index = {}

    def idx(d):
        k = _pkey(d)
        if k not in index:
            index[k] = proxy_index(d)
        return index[k]

    current = {}   # 1.32：每張卡「現在該放的位置」裡的檔名屬於那張卡，猜的舊位置不能拿走
    for c in cards:
        if c.get("proxy_dir"):
            d = _pkey(os.path.normpath(c["proxy_dir"]))
            for p in c["clips"]:
                current.setdefault((d, _stem_key(p)), set()).add(c["key"])
    claims = {}   # 記錄在案的位置：這個資料夾裡的這個檔名屬於哪張卡（用猜的舊位置不能拿到別張卡的小檔）
    for c in cards:
        rel = book.get(placed_key(src, c))
        if rel:
            d = _pkey(os.path.normpath(os.path.join(dst, rel)))
            for p in c["clips"]:
                claims[(d, _stem_key(p))] = c["key"]
    targets = {}
    plan = []   # [(card, new, olds)]
    for c in cards:
        new = c.get("proxy_dir")
        if not new:
            continue
        cands = []
        rel = book.get(placed_key(src, c))
        if rel:
            cands.append((os.path.normpath(os.path.join(dst, rel)), True))
        for lay in (LAYOUT, DEFAULT_LAYOUT):
            r = proxy_rel(c["parts"], layout=lay, naming=None)
            cands.append((os.path.join(dst, *r) if r else dst, False))
        for lay in _ALL_LAYOUTS:   # 1.32：其他分法只是猜的，下面要長度相符才搬
            if LAST_SCAN.get("dates_filtered") and not lay["date"]["on"] and split_roles(c["parts"])[0]:
                continue           # 只分析了部分日期：沒有日期層的小檔可能是沒分析到的那幾天的，不猜
            r = proxy_rel(c["parts"], layout=lay, naming=None)
            cands.append((os.path.join(dst, *r) if r else dst, GUESS))
        olds, seen = [], set()
        for d, recorded in cands:
            k = _pkey(d)
            if k in seen:
                continue
            seen.add(k)
            if not os.path.isdir(d):
                continue
            if os.path.isdir(new) and _same_dir(d, new):
                if unicodedata.normalize("NFC", os.path.normpath(d)) != unicodedata.normalize("NFC", os.path.normpath(new)):
                    notes.append("%s：新舊資料夾名稱只差大小寫，這顆硬碟視為同一個，沒有動（要改請在 Finder 手動改名）" % c["key"])
                continue
            if allowed(d):
                olds.append((d, recorded))
        if olds:
            plan.append((c, new, olds))
    # 1.25：同一個舊資料夾裡的同一個檔名，只要有兩張以上的卡把這個資料夾當成舊位置（記錄的或猜的都算），
    # 就分不出是誰的。不管其中哪張卡最後有沒有認領（例如它新位置已經有小檔），都不搬。
    listed = {}
    for c, _new, olds in plan:
        for d, _rec in olds:
            for p in c["clips"]:
                listed.setdefault((_pkey(os.path.realpath(d)), _stem_key(p)), set()).add(c["key"])
    for c, new, olds in plan:
        if not allowed(new) or c["key"] in in_source:
            notes.append("%s：新位置不在小檔資料夾裡面（或在大檔資料夾裡），沒有規劃" % c["key"])
            unsettled.add(c["key"])
            continue
        keys = {_stem_key(p) for p in c["clips"]}
        have_new = idx(new) if os.path.isdir(new) else {}
        files, froms, n_dup, n_amb, n_block, n_guess, n_nolen = [], [], 0, 0, 0, 0, 0
        amb_with, amb_names = set(), []
        for p in c["clips"]:
            key = _stem_key(p)
            in_new = find_proxy(key, have_new, keys)
            for d, recorded in olds:
                fp = find_proxy(key, idx(d), keys)
                if not fp:
                    continue
                if is_source(fp):
                    continue   # 這是大檔，絕對不搬
                who = listed.get((_pkey(os.path.realpath(d)), key), set())
                if len(who) > 1:
                    amb_with.update(who - {c["key"]})
                    amb_names.append(os.path.basename(fp))
                    n_amb += 1
                    continue
                owner = claims.get((_pkey(d), key))
                if recorded is not True and owner and owner != c["key"]:
                    n_amb += 1
                    continue
                if recorded == GUESS:
                    if in_new:
                        break   # 新位置已經有這支小檔：猜的舊位置不用管（也不用提醒）
                    # 1.32：猜的位置只憑檔名不夠（Sony 每張卡都有 C0001）：別張卡現在的位置不能拿，長度也要和大檔一樣
                    if current.get((_pkey(os.path.normpath(d)), key), set()) - {c["key"]}:
                        n_guess += 1
                        continue
                    sf, pf = file_frames(p)[0], file_frames(fp)[0]
                    if sf is None and pf is not None:
                        # 大檔是 MXF／BRAW／R3D 等讀不到長度的格式：分析了全部日期時，別天、別張卡都在清單裡，
                        # 上面「兩張卡都對得上就不搬」「別張卡現在的位置不拿」已經排除同名，可以搬；只分析部分日期就分不出來
                        if LAST_SCAN.get("dates_filtered"):
                            n_nolen += 1
                            continue
                    elif sf is None or pf is None or sf != pf:
                        n_guess += 1
                        continue
                if in_new:
                    n_dup += 1
                    break
                target = os.path.join(new, os.path.basename(fp))
                if _pkey(target) in targets or os.path.lexists(target):
                    n_block += 1
                    break
                targets[_pkey(target)] = fp
                files.append((fp, target))
                if d not in froms:
                    froms.append(d)
                break
        if n_dup:
            notes.append("%s：舊位置還留著 %d 個小檔，新位置已經有同一支的小檔，沒有動" % (c["key"], n_dup))
        if amb_names:
            notes.append("%s：舊位置有 %d 個小檔同時對得上 %s 的素材（同名），分不出是誰的，沒有搬：%s" % (
                c["key"], len(amb_names), "、".join(sorted(amb_with)),
                "、".join(amb_names[:5]) + ("…" if len(amb_names) > 5 else "")))
        if n_amb - len(amb_names):
            notes.append("%s：舊位置有 %d 個同名小檔，記錄上屬於別張卡，沒有搬" % (c["key"], n_amb - len(amb_names)))
        if n_block:
            notes.append("%s：有 %d 個小檔在新位置會撞到同名的檔，沒有搬" % (c["key"], n_block))
        if n_guess:
            notes.append("%s：有 %d 個同名小檔可能是別天或別張卡的（長度和大檔不同、或屬於別張卡），沒有搬" % (c["key"], n_guess))
        if n_nolen:
            notes.append("%s：有 %d 個同名小檔沒有搬：大檔讀不到長度（例如 MXF），又只分析了部分日期，分不出是不是這一天的。要搬的話請「分析素材」時選全部日期" % (c["key"], n_nolen))
        if n_dup or n_amb or n_block:
            unsettled.add(c["key"])
        if files:
            moves.append({"card": c, "new": new, "files": files, "from": froms})
    # 同一個舊小檔被不只一張卡認領（兩張卡的素材同名，又記在同一個舊資料夾）：檔名不能當證據，都不搬
    claimed = {}
    for m in moves:
        for a, _b in m["files"]:
            claimed.setdefault(_pkey(os.path.realpath(a)), []).append(m["card"]["key"])
    shared = {k: v for k, v in claimed.items() if len(v) > 1}
    if shared:
        hit = {}
        for m in moves:
            keep = []
            for a, b in m["files"]:
                if _pkey(os.path.realpath(a)) in shared:
                    hit.setdefault(m["card"]["key"], []).append(os.path.basename(a))
                else:
                    keep.append((a, b))
            m["files"] = keep
            m["from"] = [d for d in m["from"] if any(os.path.dirname(a) == d for a, _b in keep)]
        for k, names in hit.items():
            others = sorted({o for n in shared.values() if k in n for o in n if o != k})
            notes.append("%s：舊位置有 %d 個小檔同時對得上 %s 的素材（同名），分不出是誰的，沒有搬：%s" % (
                k, len(names), "、".join(others), "、".join(names[:5]) + ("…" if len(names) > 5 else "")))
            unsettled.add(k)
        moves = [m for m in moves if m["files"]]
    return moves, notes, unsettled


def reorg_report(moves, notes, dst, max_lines=300):
    """把 plan_reorg 的規劃寫成給人看的清單。"""
    lines = []
    if moves:
        lines.append("會搬 %d 張卡、%d 個小檔（只在小檔資料夾裡面搬，大檔不動，不會覆蓋）：" % (
            len(moves), sum(len(m["files"]) for m in moves)))
        for m in moves[:max_lines]:
            lines.append("　%s　→　%s　（%d 個）" % ("、".join(os.path.relpath(d, dst) for d in m["from"]),
                                                 os.path.relpath(m["new"], dst), len(m["files"])))
        if len(moves) > max_lines:
            lines.append("　…還有 %d 張卡" % (len(moves) - max_lines))
    else:
        lines.append("沒有需要搬的小檔：已經建好的小檔資料夾都在現在設定的位置。")
    if notes:
        lines.append("")
        lines.append("要注意：")
        lines += ["　• " + n for n in notes[:max_lines]]
    return lines


def prune_empty_dirs(dirs, root_real):
    """刪掉搬空的舊資料夾，一路往上到小檔資料夾為止。只刪空的；.DS_Store 和落單的 ._ 檔不算內容。
    回傳 (刪掉的資料夾, [(還留著東西的舊資料夾, 幾個項目)])。"""
    removed, kept = [], []
    for d0 in sorted(set(dirs), key=lambda x: -len(x)):
        d = d0
        while True:
            r = os.path.realpath(d)
            if r == root_real or not _under(r, root_real) or os.path.islink(d):
                break
            try:
                names = os.listdir(d)
            except OSError:
                break
            junk = [n for n in names if n == ".DS_Store" or (n.startswith("._") and n[2:] not in names)]
            rest = [n for n in names if n not in junk]
            if rest:
                if d == d0:
                    kept.append((d, len(rest)))
                break
            try:
                for n in junk:
                    os.remove(os.path.join(d, n))
                os.rmdir(d)
            except OSError:
                break
            removed.append(d)
            d = os.path.dirname(d)
    return removed, kept


def apply_reorg(moves, dst, log):
    """照 plan_reorg 的規劃搬小檔。只做同一顆硬碟上的改名（瞬間完成）、不覆蓋、只動小檔資料夾裡面的檔。
    回傳 (搬了幾個檔, [要注意的事], 沒搬完的卡 key)。"""
    issues, failed, n_moved, old_dirs = [], set(), 0, []
    dst_real = os.path.realpath(dst)
    for mv in moves:
        c, new = mv["card"], mv["new"]
        try:
            os.makedirs(new, exist_ok=True)
        except OSError as e:
            issues.append("%s：新資料夾建不起來（%s），沒有搬" % (c["key"], e))
            failed.add(c["key"])
            continue
        n = 0
        for a, b in mv["files"]:
            if not _under(os.path.realpath(a), dst_real) or not _under(os.path.realpath(os.path.dirname(b)), dst_real):
                issues.append("%s：%s 不在小檔資料夾裡面，沒有搬" % (c["key"], os.path.basename(a)))
                failed.add(c["key"])
                continue
            if os.path.lexists(b):
                issues.append("%s：新位置已經有 %s，沒有搬" % (c["key"], os.path.basename(b)))
                failed.add(c["key"])
                continue
            if not os.path.isfile(a):   # 規劃之後被移走、或變成資料夾：只搬檔案
                issues.append("%s：%s 已經不在舊位置（或不是檔案），沒有搬" % (c["key"], os.path.basename(a)))
                failed.add(c["key"])
                continue
            try:
                _rename_excl(a, b)
            except FileExistsError:
                issues.append("%s：新位置已經有 %s，沒有搬" % (c["key"], os.path.basename(b)))
                failed.add(c["key"])
                continue
            except OSError as e:
                issues.append("%s：%s 搬不過去（%s）" % (c["key"], os.path.basename(a), e))
                failed.add(c["key"])
                continue
            n += 1
            if os.path.dirname(a) not in old_dirs:
                old_dirs.append(os.path.dirname(a))
        n_moved += n
        log("📦 %s：%d 個小檔 → %s" % (c["key"], n, os.path.relpath(new, dst)))
    removed, kept = prune_empty_dirs(old_dirs, dst_real)
    if removed:
        log("🧹 搬空的舊資料夾已移除 %d 個" % len(removed))
    news = {_pkey(os.path.normpath(m["new"])) for m in moves}
    for d, n in kept:
        # 1.30：平鋪改回分層時，新資料夾就建在舊資料夾裡面（例：20260402 → 20260402/Acam/A001），那不算「其他檔案」
        try:
            n = sum(1 for x in os.listdir(d) if x != ".DS_Store" and not any(
                k == _pkey(os.path.join(d, x)) or k.startswith(_pkey(os.path.join(d, x)) + "/") for k in news))
        except OSError:
            pass
        if not n:
            continue
        issues.append("舊資料夾 %s 還有 %d 個其他檔案（不是這次分析到的大檔的小檔），保留沒動" % (os.path.relpath(d, dst), n))
    log("✅ 整理完成：搬了 %d 個小檔%s" % (n_moved, "，有 %d 件事要注意" % len(issues) if issues else ""))
    return n_moved, issues, failed


def adopt_timeline(project, name, old_names, log):
    """新名稱的 timeline 不存在、但舊名稱的那條存在：沿用舊的並改成新名稱。回傳 (timeline 或 None, 實際名稱)。"""
    for old in old_names:
        if not old or old == name:
            continue
        tl = find_timeline(project, old)
        if not tl:
            continue
        try:
            ok = bool(tl.SetName(name))
        except Exception:
            ok = False
        if ok:
            log("🎞 %s：沿用原本的 timeline「%s」，已改成新名稱" % (name, old))
            return tl, name
        log("🎞 %s：沿用原本的 timeline「%s」（Resolve 沒有接受改名，維持舊名稱）" % (name, old))
        return tl, old
    return None, name


def place_timeline(mp, name, bin_parts):
    """把工具建的 timeline 移到現在分層設定的分類夾（_Proxy_Timelines/…）。
    只動 _Proxy_Timelines 裡面的；移走後變空的舊分類夾一併刪掉。回傳是否有移動。"""
    root = None
    for fo in mp.GetRootFolder().GetSubFolderList() or []:
        if fo.GetName() == TL_BIN:
            root = fo
            break
    if root is None:
        return False
    found, stack = None, [(root, [])]
    while stack and not found:
        fo, path = stack.pop()
        for it in fo.GetClipList() or []:
            try:
                if it.GetName() == name and (it.GetClipProperty("Type") or "").lower() == "timeline":
                    found = (it, fo, path)
                    break
            except Exception:
                pass
        for sub in fo.GetSubFolderList() or []:
            stack.append((sub, path + [sub]))
    if not found:
        return False
    it, cur, path = found
    target = root
    for n in bin_parts:
        target = get_or_make_bin(mp, target, n)
    if [f.GetName() for f in path] == list(bin_parts):
        return False
    try:
        if not mp.MoveClips([it], target):
            return False
    except Exception:
        return False
    for fo in reversed(path):   # 舊分類夾空了就刪掉（只在 _Proxy_Timelines 裡）
        try:
            if (fo.GetClipList() or []) or (fo.GetSubFolderList() or []):
                break
            mp.DeleteFolders([fo])
        except Exception:
            break
    return True


def rename_timelines(project, cards, tl_layout, tl_prev, log):
    """專案裡已建好的 timeline 照改名規則改成新名稱（只改名稱，不動內容和它所在的分類夾）。
    回傳 (改了幾條, {這一組的代號 gid: 現在的名稱})。"""
    plain = {g.gid: g[0] for g in timeline_groups(cards, tl_layout, naming=None)}
    groups = timeline_groups(cards, tl_layout)
    same_name = {x for x, v in Counter(g[0] for g in groups).items() if v > 1}
    n, used = 0, {}
    mp = project.GetMediaPool()
    for grp in groups:
        name, gk = grp[0], grp.gid
        if name in same_name:
            continue
        if find_timeline(project, name):
            used[gk] = name
            place_timeline(mp, name, grp[1])
            continue
        tl, real = adopt_timeline(project, name, [(tl_prev or {}).get(gk), plain.get(gk)], log)
        if tl:
            used[gk] = real
            n += real == name
            place_timeline(mp, real, grp[1])
    return n, used


def list_luts():
    luts = []
    for base in LUT_DIRS:
        if not os.path.isdir(base):
            continue
        for dp, dn, fn in os.walk(base):
            dn[:] = [d for d in dn if not d.startswith(".")]
            for f in fn:
                if os.path.splitext(f)[1].lower() in (".cube", ".3dl", ".dat", ".lut", ".olut"):
                    luts.append(os.path.relpath(os.path.join(dp, f), base))
    return sorted(set(luts), key=str.lower)


# ── Resolve 動作 ─────────────────────────────────────
def get_or_make_bin(mp, parent, name):
    for f in parent.GetSubFolderList() or []:
        if f.GetName() == name:
            return f
    return mp.AddSubFolder(parent, name)


def bin_for(mp, parts):
    b = mp.GetRootFolder()
    for n in parts:
        b = get_or_make_bin(mp, b, n)
    return b


def even(x):
    return max(2, int(round(x / 2.0)) * 2)


def out_size(res_text, short_target):
    if isinstance(short_target, (tuple, list)):   # 固定尺寸（寬×高）
        return int(short_target[0]), int(short_target[1])
    try:
        w, h = [int(v) for v in str(res_text).lower().split("x")[:2]]
    except Exception:
        return None
    if short_target == -1:
        return w, h
    if short_target == -2:
        return even(w / 2.0), even(h / 2.0)
    short = min(w, h)
    if short <= short_target:
        return w, h
    k = short_target / float(short)
    return even(w * k), even(h * k)


def set_project_frame(project, size, fit, log):
    """輸出佇列用專案的時間線解析度算畫面（輸出時才讀，不是加工作時），所以整批只能用一個尺寸。
    把時間線解析度設成輸出尺寸，比例不同的素材再照 fit（Fit／Fill／Stretch／不縮放）放進去。"""
    changed = []
    if size:
        for k, v in (("timelineResolutionWidth", str(size[0])), ("timelineResolutionHeight", str(size[1]))):
            if str(project.GetSetting(k)) != v:
                if project.SetSetting(k, v):
                    changed.append(k)
                else:
                    log("    ⚠️ 專案設定 %s 改不動" % k)
    for k in ("timelineInputResMismatchBehavior", "timelineOutputResMismatchBehavior"):
        if fit and project.GetSetting(k) != fit and not project.SetSetting(k, fit):
            log("    ⚠️ 專案設定 %s 改不動" % k)
    if changed:
        log("🖼 專案時間線解析度改成 %d×%d（輸出佇列照這個尺寸，輸出完才能改回）" % tuple(size))


def ensure_audio_preset(resolve, project, ch, log):
    """匯入聲音 Channels 用的輸出預設（Same as source 只能這樣帶進去），回傳預設名稱。"""
    name = "轉檔小精靈_聲音同來源" if ch == -1 else "轉檔小精靈_聲音%d聲道" % ch
    try:
        if name in (project.GetRenderPresetList() or []):
            project.DeleteRenderPreset(name)   # 每次重建，避免被改過
        d = tempfile.mkdtemp(prefix="pf_preset_")
        fn = os.path.join(d, name + ".xml")
        with open(fn, "w", encoding="utf-8") as fh:
            fh.write(PRESET_XML.replace("{DBID}", str(uuid.uuid4())).replace("{CH}", str(ch)))
        ok = resolve.ImportRenderPreset(fn)
        shutil.rmtree(d, ignore_errors=True)
        if ok and name in (project.GetRenderPresetList() or []):
            return name
    except Exception as e:
        log("    ⚠️ %s" % e)
    log("⚠️ 無法套用聲音軌道設定，聲音會用 Resolve 目前的設定")
    return None


DATE_RE = re.compile(r"^(\d{8}|\d{6})(?!\d)")


def card_date(card):
    """拍攝日期：從大檔路徑往上找最近一個開頭是 6 或 8 位數字的資料夾（261130、20260402_…）。
    找不到時用這張卡最早一支素材的修改日期（相機寫檔的日期），換一天再執行名稱也不會變；都讀不到才用今天。"""
    if card["clips"]:
        for seg in reversed(os.path.dirname(card["clips"][0]).split(os.sep)):  # 由卡號往上找最近的日期
            m = DATE_RE.match(seg)
            if m:
                return m.group(1)
        times = []
        for p in card["clips"]:
            try:
                times.append(os.path.getmtime(p))
            except OSError:
                pass
        if times:
            return time.strftime("%y%m%d", time.localtime(min(times)))
    return time.strftime("%y%m%d")


def timeline_name(card, parts=None):
    """timeline 名稱：日期_機器_卡號（不加前綴）。"""
    parts = card["parts"] if parts is None else parts
    d = card_date(card)
    rest = [p for p in parts if not (p == d or p.startswith(d + "_") or p.startswith(d + " "))]
    return "_".join([d] + rest)


def find_timeline(project, name):
    for i in range(1, (project.GetTimelineCount() or 0) + 1):
        t = project.GetTimelineByIndex(i)
        if t and t.GetName() == name:
            return t
    return None


def apply_lut(items, lut, log):
    """items：timeline 上的片段（TimelineItem）清單，LUT 加在第 1 個節點。"""
    n_ok = 0
    items = list(items or [])
    for it in items:
        try:
            g = it.GetNodeGraph()
            if g and g.SetLUT(1, lut):
                n_ok += 1
        except Exception:
            pass
    if items and n_ok < len(items):
        log("    ⚠️ LUT 只套上 %d/%d 支（檢查 LUT 路徑）" % (n_ok, len(items)))
    return n_ok


LUT_PREVIEW = "_LUT預覽"   # 1.33：套 LUT 時給 Resolve 主畫面看的暫用 timeline（放在 _Proxy_Check/_LUT預覽）


def preview_lut(resolve, card, lut):
    """1.33：在 Resolve 調色頁顯示這張卡第一支套上 LUT 的樣子。回傳 (成功?, 說明)。
    只會：把那一支匯入它自己的卡號 bin（之後做小檔本來就會匯入）、重建工具自己的「_LUT預覽」timeline。大檔不動。"""
    try:
        project = resolve.GetProjectManager().GetCurrentProject()
    except Exception:
        project = None
    if not project:
        return False, "沒有開啟的 Resolve 專案，不能預覽（LUT 還是會在做小檔時套上）"
    try:
        if project.IsRenderingInProgress():
            return False, "Resolve 正在輸出，先不預覽（LUT 還是會在做小檔時套上）"
    except Exception:
        pass
    clips = [p for p in card.get("clips") or [] if os.path.isfile(p)]
    if not clips:
        return False, "%s 找不到可以預覽的影片" % card["key"]
    first = clips[0]
    mp = project.GetMediaPool()
    b = bin_for(mp, card["parts"])
    item = None
    for it in b.GetClipList() or []:
        if _pkey(it.GetClipProperty("File Path") or "") == _pkey(first):
            item = it
            break
    if item is None:
        mp.SetCurrentFolder(b)
        got = mp.ImportMedia([first]) or []
        item = got[0] if got else None
    if item is None:
        return False, "Resolve 無法匯入 %s，不能預覽" % os.path.basename(first)
    name = LUT_PREVIEW
    old = find_timeline(project, name)
    if old and _in_check_bin(mp, name, LUT_PREVIEW):
        mp.DeleteTimelines([old])
    elif old:
        name = name + "_2"
        while find_timeline(project, name):
            name += "_"
    tl_bin = bin_for_under(mp, get_or_make_bin(mp, mp.GetRootFolder(), CHECK_BIN), [LUT_PREVIEW])
    mp.SetCurrentFolder(tl_bin)
    tl = mp.CreateEmptyTimeline(name)
    if not tl:
        return False, "建立預覽 timeline 失敗"
    project.SetCurrentTimeline(tl)
    got = mp.AppendToTimeline([item]) or []
    if not got:
        return False, "預覽 timeline 放不進 %s" % os.path.basename(first)
    if lut:
        try:
            g = got[0].GetNodeGraph()
            ok = bool(g and g.SetLUT(1, lut))
        except Exception:
            ok = False
        if not ok:
            return False, "LUT「%s」套不上去（請確認 LUT 檔還在 Resolve 的 LUT 資料夾）" % os.path.basename(lut)
    try:
        resolve.OpenPage("color")
    except Exception:
        pass
    return True, "%s 第一支（%s）%s" % (card["key"], os.path.basename(first),
                                      ("套上「%s」" % os.path.basename(lut)) if lut else "不加 LUT")


def run_pipeline(resolve, cards, opts, log):
    """opts: make_dirs, do_import, make_tl, add_jobs, start_render,
             fmt(顯示名稱), res(short target), luts{key: lut or ''}"""
    pm = resolve.GetProjectManager()
    project = pm.GetCurrentProject()
    if not project:
        log("❌ 沒有開啟的 Resolve 專案")
        opts["blocked"] = True
        return ["沒有開啟的 Resolve 專案，沒有執行"]
    try:
        busy = bool(project.IsRenderingInProgress())
    except Exception:
        busy = False
    if busy:   # 1.26：Resolve 正在輸出時不改專案、不動佇列（會改到正在輸出的解析度、刪到待輸出的工作）
        log("❌ Resolve 正在輸出，沒有執行。請等輸出結束（或在 Deliver 停止輸出）再按一次「開始做小檔」")
        opts["blocked"] = True
        return ["Resolve 正在輸出，沒有執行：請等輸出結束（或在 Deliver 停止輸出）再按一次「開始做小檔」"]
    if opts.get("src") and (opts.get("make_dirs") or opts.get("add_jobs")):
        dst0 = opts.get("dst") or ""
        inside = proxy_in_source(cards, opts["src"], dst0) if dst0 else [
            c["key"] for c in cards if c.get("proxy_dir")
            and _under(_pkey(os.path.realpath(c["proxy_dir"])), _pkey(os.path.realpath(opts["src"])))]
        if inside:   # 1.26：介面以外的呼叫也要擋（小檔不能放進大檔資料夾）
            log("❌ 有 %d 張卡的小檔會被放進大檔資料夾裡面，沒有執行" % len(inside))
            opts["blocked"] = True
            return ["有 %d 張卡的小檔會被放進大檔資料夾裡面，沒有執行" % len(inside)]
    mp = project.GetMediaPool()
    job_ids = []
    issues = []          # 需要使用者注意的事（會跳警示）
    n_expected = n_in_pool = n_on_tl = 0
    covered = set()      # 已有輸出工作（或小檔已齊）的卡
    t0 = time.time()
    if (opts.get("make_dirs") or opts.get("add_jobs")) and not all(c.get("proxy_dir") for c in cards):
        log("❌ 還沒選小檔要放哪裡：請先在「小檔要放哪裡」選好位置（只匯入或只建 timeline 的話，到「進階設定」取消「建立小檔資料夾」和「加入 Deliver 輸出佇列」就不用選）")
        opts["blocked"] = True
        return ["還沒選小檔資料夾，沒有執行"]
    if opts.get("make_dirs") or opts.get("add_jobs"):
        bad = proxy_conflicts(cards)
        if bad:
            log("❌ 小檔資料夾分層會讓 %d 個檔案同名互相覆蓋，請在「看預覽／變更分層…」打開「卡號層」，或調整改名規則：" % len(bad))
            for b in bad[:10]:
                log("    " + b)
            opts["blocked"] = True
            return ["有 %d 個檔案同名會互相覆蓋，沒有執行：" % len(bad)] + bad[:20]
        merged = naming_merges(cards)
        if merged:
            # 改名規則讓原本分開的卡放進同一個資料夾（例：20260706_彩排 和 20260706_正式 都變成 20260706）
            log("❌ 改名規則會讓不同卡號的小檔放進同一個資料夾，請調整規則：")
            for b in merged[:10]:
                log("    " + b)
            opts["blocked"] = True
            return ["改名規則會讓 %d 個資料夾混進不同卡的小檔，沒有執行。請調整改名規則：" % len(merged)] + merged[:20]

    # 1. 建資料夾
    if opts.get("make_dirs"):
        n = 0
        for c in cards:
            if not os.path.isdir(c["proxy_dir"]):
                os.makedirs(c["proxy_dir"], exist_ok=True)
                n += 1
        log("📁 小檔資料夾：新建 %d 個（共 %d 張卡）" % (n, len(cards)))

    # 2. 匯入（每個日期資料夾存一次專案）
    clip_map = {}
    if opts.get("do_import") or opts.get("make_tl"):
        last_top = None
        for c in cards:
            top = c["parts"][0] if c["parts"] else ""
            if opts.get("do_import") and last_top is not None and top != last_top:
                pm.SaveProject()
                log("💾 已存檔（%s）" % last_top)
            last_top = top
            b = bin_for(mp, c["parts"])
            have = {}   # 用正規化後的路徑比對（大小寫、Unicode 組合形式不同也算同一個檔）
            for it in b.GetClipList() or []:
                fp = it.GetClipProperty("File Path")
                if fp:
                    have[_pkey(fp)] = it
            new = [p for p in c["clips"] if _pkey(p) not in have]
            if new and opts.get("do_import"):
                mp.SetCurrentFolder(b)
                got = mp.ImportMedia(new) or []
                for it in got:
                    have[_pkey(it.GetClipProperty("File Path"))] = it
                log("📥 %s：匯入 %d 支（已有 %d）" % (c["key"], len(got), len(c["clips"]) - len(new)))
                miss = [os.path.basename(p) for p in new if _pkey(p) not in have]
                if miss:
                    log("    ⚠️ Resolve 無法匯入：%s" % "、".join(miss))
                    issues.append("%s：Resolve 無法匯入 %d 支（%s）" % (c["key"], len(miss), "、".join(miss[:8])))
            elif opts.get("do_import"):
                log("📥 %s：已匯入過，略過" % c["key"])
            if c.get("skipped") and opts.get("do_import"):
                log("    ⏭ 略過壞檔/暫存檔：%s" % "、".join(os.path.basename(p) for p in c["skipped"]))
            clip_map[c["key"]] = [have[_pkey(p)] for p in c["clips"] if _pkey(p) in have]
            n_expected += len(c["clips"])
            n_in_pool += len(clip_map[c["key"]])
        if opts.get("do_import"):
            pm.SaveProject()
            log("💾 已存檔（匯入完成）")

    # 3. timeline + LUT（每張卡一條，或每台機器一條）
    timelines = {}
    if opts.get("make_tl"):
        tl_root = get_or_make_bin(mp, mp.GetRootFolder(), TL_BIN)
        groups = timeline_groups(cards, opts.get("tl_layout"))  # [(名稱, 分類夾層級, [cards])]
        # 改名規則變了：同一組卡原本的 timeline（舊名稱）要沿用，不能再建一條
        plain_names = {g.gid: g[0] for g in timeline_groups(cards, opts.get("tl_layout"), naming=None)}
        tl_prev = opts.get("tl_prev") or {}
        tl_used = opts.setdefault("tl_used", {})
        same_name = {n for n, v in Counter(g[0] for g in groups).items() if v > 1}
        last_top = None
        for grp in groups:
            name, bin_parts, gcards = grp
            gk = grp.gid
            if name in same_name:   # 還是同名：共用一條 timeline 會讓小檔輸出到錯的資料夾，寧可不做
                msg = "%s：有不只一組卡會用到這個 timeline 名稱，沒有處理（%s）。請調整改名規則或資料夾名稱" % (
                    name, "、".join(c["key"] for c in gcards[:3]))
                log("⚠️ " + msg)
                issues.append(msg)
                continue
            top = gcards[0]["parts"][0] if gcards[0]["parts"] else ""
            if last_top is not None and top != last_top:
                pm.SaveProject()
                log("💾 已存檔（timeline：%s）" % last_top)
            last_top = top
            items = [it for c in gcards for it in (clip_map.get(c["key"]) or [])]
            if not items:
                log("⚠️ %s：Media Pool 裡沒有素材，略過 timeline" % name)
                continue
            tl = find_timeline(project, name)
            if not tl:
                tl, name = adopt_timeline(project, name, [tl_prev.get(gk), plain_names.get(gk)], log)
            if tl:
                log("🎞 %s：timeline 已存在，沿用" % name)
                if place_timeline(mp, name, bin_parts):
                    log("    📂 移到 %s/%s" % (TL_BIN, "/".join(bin_parts)))
                on_tl = set()
                for it in tl.GetItemListInTrack("video", 1) or []:
                    try:
                        on_tl.add(_pkey(it.GetMediaPoolItem().GetClipProperty("File Path")))
                    except Exception:
                        pass
                lack = [it for it in items if _pkey(it.GetClipProperty("File Path")) not in on_tl]
                if lack and len(gcards) == 1:   # 一張卡一條：新素材直接接在後面
                    try:
                        project.SetCurrentTimeline(tl)
                        mp.AppendToTimeline(lack)
                        log("    ➕ 補上新素材 %d 支" % len(lack))
                    except Exception as e:
                        log("    ⚠️ 補素材失敗：%s" % e)
                elif lack:
                    msg = "%s：舊 timeline 少了 %d 支新素材。請刪掉這條 timeline 再執行一次，才會全部輸出" % (name, len(lack))
                    log("    ⚠️ " + msg)
                    issues.append(msg)
            else:
                # 照大檔來源分層：_Proxy_Timelines/日期/機器/
                tl_bin = tl_root
                for n in bin_parts:
                    tl_bin = get_or_make_bin(mp, tl_bin, n)
                mp.SetCurrentFolder(tl_bin)
                tl = mp.CreateTimelineFromClips(name, items)
                if not tl:
                    log("❌ %s：建立 timeline 失敗" % name)
                    continue
                log("🎞 %s/%s：%d 張卡、%d 支　%s" % (TL_BIN, "/".join(bin_parts), len(gcards), len(items), name))
            tl_used[gk] = name
            # timeline 上每支片段屬於哪張卡（依大檔路徑）
            owner = {_pkey(p): c["key"] for c in gcards for p in c["clips"]}
            per_card = {}
            tl_items = tl.GetItemListInTrack("video", 1) or []
            n_extra = 0
            for it in tl_items:
                try:
                    fp = _pkey(it.GetMediaPoolItem().GetClipProperty("File Path"))
                except Exception:
                    fp = None
                if fp in owner:
                    per_card.setdefault(owner[fp], []).append(it)
                else:
                    n_extra += 1
            # 1.25：V2 以上的影像軌（疊加片段、字幕、調整片段）也算別的片段：輸出時會一起燒進小檔
            hi_items = []
            try:
                n_vt = int(tl.GetTrackCount("video") or 1)
            except Exception:
                n_vt = 1

            def _off(kind, ti=None, it=None):
                """1.26：關掉的軌道、停用的片段不會輸出，不算。只有 API 明確回傳 False 才算關掉（讀不到就當開著）。"""
                try:
                    if it is not None:
                        return it.GetClipEnabled() is False
                    return tl.GetIsTrackEnabled(kind, ti) is False
                except Exception:
                    return False
            for ti in range(2, n_vt + 1):
                if _off("video", ti):
                    continue
                try:
                    hi_items += [it for it in (tl.GetItemListInTrack("video", ti) or []) if not _off("video", it=it)]
                except Exception:
                    pass
            # 1.25：音訊軌上不是這些卡的聲音（例如手動加的音樂）也會混進小檔的聲音。字幕軌不處理。
            # 1.26：同一條 timeline 有幾張卡時，只看路徑會放過「別支（別張卡）的聲音被拉到這支底下」。
            # 聲音要落在 V1 上同一支大檔的片段範圍內才算自己的。
            v1_span = {}
            for it in tl_items:
                try:
                    fp = _pkey(it.GetMediaPoolItem().GetClipProperty("File Path"))
                    v1_span.setdefault(fp, []).append((it.GetStart(), it.GetEnd()))
                except Exception:
                    pass
            try:
                n_at = int(tl.GetTrackCount("audio") or 0)
            except Exception:
                n_at = 0
            for ti in range(1, n_at + 1):
                if _off("audio", ti):
                    continue
                try:
                    a_items = list(tl.GetItemListInTrack("audio", ti) or [])
                except Exception:
                    a_items = []
                for it in a_items:
                    if _off("audio", it=it):
                        continue
                    try:
                        fp = _pkey(it.GetMediaPoolItem().GetClipProperty("File Path"))
                        a0, a1 = it.GetStart(), it.GetEnd()
                    except Exception:
                        fp, a0, a1 = None, None, None
                    own = fp in owner and a0 is not None and any(
                        v0 <= a0 and a1 <= v1 for v0, v1 in v1_span.get(fp, []))
                    if not own:
                        hi_items.append(it)
            if hi_items:
                log("    ⚠️ %s：V2 以上的影像軌或音訊軌有 %d 個不屬於這些卡的片段，只輸出這些卡自己的範圍，範圍內有這種片段的卡不排輸出" % (name, len(hi_items)))
                n_extra += len(hi_items)
            if n_extra:
                # 同名的 timeline 上有別的片段（可能是自己建的，或手動加過東西）：整條輸出會把它們也輸出到小檔資料夾
                log("    ⚠️ %s：timeline 上有 %d 支不是這次分析到的片段，只輸出這些卡自己的範圍" % (name, n_extra))
            n_here = sum(len(v) for v in per_card.values())
            n_on_tl += n_here
            if n_here < len(items):
                msg = "%s：timeline 上只有 %d 支，應該有 %d 支" % (name, n_here, len(items))
                log("    ⚠️ " + msg)
                issues.append(msg)
            for c in gcards:
                titems = per_card.get(c["key"], [])
                lut = (opts.get("luts") or {}).get(c["key"], "")
                if lut and titems:
                    n = apply_lut(titems, lut, log)
                    log("    🎨 %s LUT：%s（%d 支）" % (c["parts"][-1] if c["parts"] else "", os.path.basename(lut), n))
                    if n < len(titems):
                        issues.append("%s：LUT「%s」只套上 %d／%d 支（請確認 LUT 檔還在）" % (
                            c["key"], os.path.basename(lut), n, len(titems)))
                rng = None
                by_range = len(gcards) > 1 or bool(n_extra)
                if by_range and titems:  # 一條 timeline 有多張卡（或有別的片段）：用入出點只輸出這張卡
                    rng = (min(i.GetStart() for i in titems), max(i.GetEnd() for i in titems) - 1)
                    mine = set(id(i) for i in titems)
                    other = [i for i in tl_items if id(i) not in mine and rng[0] <= i.GetStart() <= rng[1]]
                    over = [i for i in hi_items if i.GetStart() <= rng[1] and i.GetEnd() - 1 >= rng[0]]
                    if over:   # 1.25：範圍內有疊加在上面影像軌、或音訊軌上別的聲音：會被一起輸出進小檔
                        msg = "%s：%s 的範圍內有 V2 以上影像軌或音訊軌上別的片段（%d 個），沒有排輸出。請移掉這些片段，或刪掉這條 timeline 再執行一次" % (
                            name, c["parts"][-1] if c["parts"] else c["key"], len(over))
                        log("    ⚠️ " + msg)
                        issues.append(msg)
                        continue
                    if other:   # 這張卡的片段中間夾了別的片段：照入出點輸出會把別的片段也輸出到這張卡
                        msg = "%s：%s 的片段在 timeline 上不連續，沒有排輸出。請刪掉這條 timeline 再執行一次" % (
                            name, c["parts"][-1] if c["parts"] else c["key"])
                        log("    ⚠️ " + msg)
                        issues.append(msg)
                        continue
                if by_range and not titems:
                    continue   # 這張卡在 timeline 上沒有片段：不能排（沒有入出點會輸出整條 timeline）
                timelines[c["key"]] = (tl, clip_map.get(c["key"]) or [], rng, list(titems))
        pm.SaveProject()
        log("💾 已存檔（timeline 完成）")

    # 4. 輸出工作
    if opts.get("add_jobs"):
        fmt = opts.get("fmt", FORMATS[0][0])
        # 合併：同一條 timeline、輸出到同一個資料夾的相鄰卡號 → 只排一個工作
        specs = []
        for c in cards:
            if c["key"] not in timelines:
                continue
            tl, items, rng, titems = timelines[c["key"]]
            last = specs[-1] if specs else None
            # 1.26：只有緊接在上一段後面才合併。timeline 上順序和卡號相反時（後一張卡在前面）
            # 舊寫法會把前面那段吞掉、整張卡漏輸出
            if (last and rng and last["rng"] and last["tl"].GetName() == tl.GetName()
                    and last["dir"] == c["proxy_dir"] and last["rng"][0] <= rng[0] <= last["rng"][1] + 1):
                last["rng"] = (last["rng"][0], max(last["rng"][1], rng[1]))
                last["names"].append(c["parts"][-1] if c["parts"] else "")
                last["cards"].append(c)
                last["titems"] += titems
                continue
            specs.append({"tl": tl, "items": items, "rng": rng, "dir": c["proxy_dir"], "cards": [c],
                          "names": [c["parts"][-1] if c["parts"] else ""], "titems": list(titems)})
        # 佇列裡已經有一模一樣的工作就不再加（避免重跑時重複）
        existing = {}
        for j in (project.GetRenderJobList() or []):
            existing.setdefault((_tlkey(j.get("TimelineName")), _jkey(j.get("TargetDir")),
                                 j.get("MarkIn"), j.get("MarkOut"), j.get("RenderMode")), []).append(j.get("JobId"))

        def job_state(jid):
            try:
                return (project.GetRenderJobStatus(jid) or {}).get("JobStatus") or ""
            except Exception:
                return ""

        def waiting_cover(tname, tdir, span, exact_from=None):
            """佇列裡還沒輸出、而且入出點完整涵蓋 span 的工作（同一條 timeline、同一個資料夾）。
            1.25 追加：用入出點加入的工作，範圍在加入時就固定，之後 timeline 補上的片段、或別段缺片，
            舊工作不會輸出；只看名稱就沿用會把它們跳過。範圍不明時不算涵蓋（寧可重複排，不能漏）。
            1.25（MBP 實機確認）：「整條 timeline」的工作（SelectAllFrames）在佇列裡顯示的是加入當時的範圍，
            但真的輸出時會輸出整條「現在的」timeline。API 分不出這兩種工作，所以只缺幾支（exact_from＝timeline
            起點）時，只沿用範圍「剛好等於」這一段、而且不是從 timeline 起點開始的工作（整條工作一定從起點開始），
            避免沿用到會連好的小檔一起重新輸出的工作。"""
            if not span:
                return None
            for e, jids in existing.items():
                if e[0] != tname or e[1] != tdir or (e[4] or "Individual clips") != "Individual clips":
                    continue
                try:
                    a, b = int(e[2]), int(e[3])
                except Exception:
                    continue
                if exact_from is not None:
                    ok = (a, b) == (int(span[0]), int(span[1])) and a != int(exact_from)
                else:
                    ok = a <= int(span[0]) and int(span[1]) <= b
                if ok:
                    for jid in jids:
                        if job_state(jid) not in ("Complete", "Failed", "Cancelled"):
                            return jid
            return None
        n_skip = n_have = n_redo = 0
        adv = dict(DEFAULT_ADV, **(opts.get("adv") or {}))
        is_preset = fmt.startswith(PRESET_TAG)
        res = opts.get("res", RESOLUTIONS[0][1])
        fit = opts.get("fit") or FITS[0][1]
        if res == 0 and not is_preset:
            res = RESOLUTIONS[0][1]   # 「依輸出預設」只對 Resolve 輸出預設有意義
        if str(adv["w"]).strip().isdigit() and str(adv["h"]).strip().isdigit():
            res = (even(int(adv["w"])), even(int(adv["h"])))   # 進階：自訂解析度
        ext = codec = ""
        if not is_preset:
            ext, codec = [(e, k) for (n, e, k) in FORMATS if n == fmt][0]
        # 聲音：Same as Source 只能用輸出預設帶進去；也順便把其他輸出設定歸零，避免沿用上一次的
        base_preset = None
        prep = {"done": False}
        acodec = dict(AUDIO_CODECS).get(adv.get("acodec"), "") or ("aac" if ext == "mp4" else "lpcm")
        if acodec == "lpcm" and ext == "mp4":
            log("⚠️ .mp4 不能放 Linear PCM，聲音改用 AAC")
            acodec = "aac"
        todo = [sp for sp in specs]

        def prepare():
            """1.26：真的要排（或沿用）工作時才做：建暫用聲音預設、改專案解析度。
            小檔都齊、這次不排工作時，專案設定一律不動（使用者可能已把解析度調回 4K 準備調光）。"""
            nonlocal base_preset
            if prep["done"]:
                return
            prep["done"] = True
            if not is_preset:
                base_preset = ensure_audio_preset(resolve, project, dict(ATRACKS).get(adv.get("atrack"), -1), log)
            # 畫面尺寸：輸出時才讀專案的時間線解析度，所以整批設成同一個
            if isinstance(res, (tuple, list)):
                set_project_frame(project, res, fit, log)
            elif res == -2 and todo:
                halves = [out_size(sp["items"][0].GetClipProperty("Resolution"), -2) for sp in todo]
                main = Counter(h for h in halves if h).most_common(1)
                if main:
                    main = main[0][0]
                    set_project_frame(project, main, fit, log)
                    odd = sorted({sp["tl"].GetName() for sp, h in zip(todo, halves)
                                  if h and h[0] * main[1] != h[1] * main[0]})
                    if odd:
                        log("    ⚠️ 這些 timeline 的比例和 %d×%d 不同，會照「比例不同時」放入：%s"
                            % (main[0], main[1], "、".join(odd[:5]) + ("…" if len(odd) > 5 else "")))
            elif fit:
                set_project_frame(project, None, fit, log)
        kept, touched = set(), set()   # 1.25：這次沿用或新加的工作；排過工作的（timeline, 資料夾）
        try:
            for sp in specs:
                tl, items, rng = sp["tl"], sp["items"], sp["rng"]
                c = {"proxy_dir": sp["dir"]}
                key = (_tlkey(tl.GetName()), _jkey(sp["dir"]),
                       int(rng[0]) if rng else None, int(rng[1]) if rng else None, "Individual clips")
                if rng:
                    same = list(existing.get(key, []))
                else:
                    same = [jid for e, jids in existing.items() if e[0] == key[0] and e[1] == key[1] for jid in jids]
                # 還要輸出幾支：沒有小檔的＋小檔壞掉的。Resolve 匯不進來的大檔不算（排了也輸出不出來，匯入時已經警示過）
                n_miss = n_broken = 0
                why_broken = []
                need = set()   # 1.25：要輸出的大檔（缺片）
                for cc in sp["cards"]:
                    in_pool = {}   # 這張卡在 Media Pool 裡的大檔 → 影格數
                    for it in (clip_map.get(cc["key"]) or []):
                        try:
                            nfr = int(float(it.GetClipProperty("Frames") or 0))
                        except Exception:
                            nfr = 0
                        in_pool[_pkey(it.GetClipProperty("File Path"))] = nfr
                    # 用 Resolve 輸出預設時可能會換幀率，長度不能直接比，只看檔案結構
                    m, b = proxy_state(cc, None if is_preset else in_pool)
                    n_miss += sum(_pkey(x) in in_pool for x in m)
                    bb = [x for x in b if _pkey(x[0]) in in_pool]
                    need.update(_pkey(x) for x in m if _pkey(x) in in_pool)
                    need.update(_pkey(x[0]) for x in bb)
                    n_broken += len(bb)
                    why_broken += ["%s：%s" % (os.path.basename(x[1]), x[2]) for x in bb]
                lacking = n_miss + n_broken
                tis_all = sp.get("titems") or []
                full = rng or ((min(i.GetStart() for i in tis_all), max(i.GetEnd() for i in tis_all) - 1) if tis_all else None)
                # 1.25（MBP 實機）：只缺其中幾支時，不能沿用涵蓋整段的舊工作，否則好的小檔也會被重新輸出、覆蓋。
                def _ip0(i):
                    try:
                        return _pkey(i.GetMediaPoolItem().GetClipProperty("File Path"))
                    except Exception:
                        return None
                some_ok = bool(lacking and not adv.get("redo") and tis_all
                               and not all(_ip0(i) in need for i in tis_all))
                partial = [jid for jid in same if job_state(jid) not in ("Complete", "Failed", "Cancelled")]
                # 用 Resolve 輸出預設時沒辦法比長度：佇列裡最後一次相同的工作如果失敗或被取消，就當作沒輸出完
                unsure = bool(is_preset and same and job_state(same[-1]) in ("Failed", "Cancelled"))
                if not lacking and not adv.get("redo") and not unsure:
                    # 小檔都齊了：不管佇列有沒有被清過、資料夾有沒有搬過，都不重複輸出。
                    # 1.26：這個判斷要在沿用舊工作之前。以前先沿用，勾「直接輸出」時好的小檔會被重新輸出、覆蓋，
                    # 也會把同一條 timeline 其他還沒輸出的工作當成被取代而刪掉。這裡佇列完全不動。
                    n_have += 1
                    covered.update(cc["key"] for cc in sp["cards"])
                    continue
                # 1.26：勾「已有小檔也重新輸出」時不沿用佇列裡的舊工作（可能是換規格前排的）；
                # 只輸出這張卡的範圍（rng）時，不沿用從 timeline 起點開始的工作（可能是整條 timeline 的工作，
                # 輸出時會連 timeline 上別的片段一起輸出）。
                if some_ok or adv.get("redo"):
                    wjid = None
                elif rng:
                    try:
                        tl_start0 = int(tl.GetStartFrame())
                    except Exception:
                        tl_start0 = int(rng[0])
                    wjid = waiting_cover(key[0], key[1], full, exact_from=tl_start0)
                else:
                    wjid = waiting_cover(key[0], key[1], full)
                if wjid:
                    # 佇列裡已有還沒輸出、而且範圍涵蓋整段的工作：沿用
                    prepare()
                    kept.add(wjid); touched.add(key[:2])
                    n_skip += 1
                    covered.update(cc["key"] for cc in sp["cards"])
                    if opts.get("start_render"):
                        job_ids.append(wjid)
                    continue
                if n_broken:
                    log("    ↻ %s：有 %d 個小檔不能用，重新輸出（%s）" % (
                        tl.GetName(), n_broken, "；".join(why_broken[:3]) + ("…" if len(why_broken) > 3 else "")))
                elif unsure and not lacking:
                    log("    ↻ %s：上一次的輸出工作失敗或被取消，重新加入" % tl.GetName())
                elif not lacking:
                    n_redo += 1
                elif partial and some_ok:
                    # 1.26（Mac Studio 實機）：舊工作沒有涵蓋任何好的小檔時（只是範圍不夠），不能說「會連好的小檔一起重新輸出」
                    ok_spans = [(i.GetStart(), i.GetEnd() - 1) for i in tis_all if _ip0(i) not in need]
                    jspan = {jid: (e[2], e[3]) for e, jids in existing.items() for jid in jids}
                    def _hits_ok(jid):
                        try:
                            a, b = int(jspan[jid][0]), int(jspan[jid][1])
                        except Exception:
                            return True
                        return any(a <= y and x <= b for x, y in ok_spans)
                    if any(_hits_ok(j) for j in partial):
                        log("    ↻ %s：只缺 %d 支；佇列裡的舊工作會連已經好的小檔一起重新輸出，不沿用，另外加入只輸出缺片的工作" % (tl.GetName(), lacking))
                    else:
                        log("    ↻ %s：佇列裡的舊工作沒有涵蓋全部要輸出的片段（少 %d 支），不沿用，另外加入只輸出缺片的工作" % (tl.GetName(), lacking))
                elif partial:
                    log("    ↻ %s：佇列裡的舊工作沒有涵蓋全部要輸出的片段（少 %d 支，可能是後來補進的素材），另外加入" % (tl.GetName(), lacking))
                elif same:
                    log("    ↻ %s：先前的輸出工作沒有完成或小檔不齊（少 %d 支），重新加入" % (tl.GetName(), lacking))
                # 1.25（Sigma 決定）：有缺片時只輸出缺的那幾支，不覆蓋已經好的小檔。
                # timeline 上連續的缺片合成一段，每段排一個入出點工作。全部都缺、勾了「已有小檔也重新輸出」、
                # 或用輸出預設而上次工作失敗（分不出哪幾支）時，照舊整個範圍一個工作。
                ranges, n_part, counts = [rng], 0, {}
                if lacking and not adv.get("redo"):
                    tis = sorted(sp.get("titems") or [], key=lambda i: i.GetStart())
                    def _ip(i):
                        try:
                            return _pkey(i.GetMediaPoolItem().GetClipProperty("File Path"))
                        except Exception:
                            return None
                    flags = [_ip(i) in need for i in tis]
                    if tis and not all(flags):
                        ranges, run, k = [], None, 0
                        for i, f in zip(tis, flags):
                            if f:
                                run = [i.GetStart(), i.GetEnd() - 1] if run is None else [run[0], i.GetEnd() - 1]
                                n_part += 1
                                k += 1
                            elif run is not None:
                                ranges.append(tuple(run)); counts[tuple(run)] = k; run, k = None, 0
                        if run is not None:
                            ranges.append(tuple(run)); counts[tuple(run)] = k
                for job_rng in ranges:
                    if job_rng is not rng:
                        try:
                            tl_start = int(tl.GetStartFrame())
                        except Exception:
                            tl_start = int(job_rng[0])   # 讀不到起點：從這一段開頭算，等於不沿用從這裡開始的工作
                        wait2 = waiting_cover(key[0], key[1], job_rng, exact_from=tl_start)
                        if wait2:   # 涵蓋這一段的工作已經在佇列裡、還沒輸出：沿用
                            prepare()
                            kept.add(wait2); touched.add(key[:2])
                            n_skip += 1
                            covered.update(cc["key"] for cc in sp["cards"])
                            if opts.get("start_render"):
                                job_ids.append(wait2)
                            continue
                    prepare()
                    project.SetCurrentTimeline(tl)
                    if is_preset:
                        if not project.LoadRenderPreset(fmt[len(PRESET_TAG):]):
                            log("❌ 找不到輸出預設：%s" % fmt)
                            opts["blocked"] = True
                            return issues + ["找不到輸出預設：%s，沒有排輸出" % fmt]
                    elif base_preset:
                        project.LoadRenderPreset(base_preset)
                    project.SetCurrentRenderMode(0)  # Individual clips
                    base = {"TargetDir": c["proxy_dir"], "SelectAllFrames": True, "UseUniqueFilenames": False}
                    if job_rng:  # 每台機器一條 timeline／只輸出缺片：用入出點只輸出這個範圍
                        base.update({"SelectAllFrames": False, "MarkIn": int(job_rng[0]), "MarkOut": int(job_rng[1])})
                    settings = dict(base)
                    if not is_preset:
                        project.SetCurrentRenderFormatAndCodec(ext, codec)
                        settings.update({"ExportVideo": True, "ExportAudio": bool(adv["audio"]),
                                         "DataBurnIn": BURN.get(adv["burn"], "None")})
                        if adv["audio"]:
                            settings["AudioCodec"] = acodec
                            if acodec == "lpcm":
                                settings["AudioBitDepth"] = int(adv["bits"] or 24)
                        if codec in ("H264", "H265"):
                            if adv["quality"] == "指定位元率" and str(adv["bitrate"]).strip().isdigit():
                                settings["VideoQuality"] = int(adv["bitrate"])
                            else:
                                settings["VideoQuality"] = QUALITY.get(adv["quality"], 0)
                        if adv["netopt"]:
                            settings["NetworkOptimization"] = True
                    if res == -1:
                        settings["RenderAtSourceResolution"] = True   # 原尺寸：每支照自己的解析度
                    elif not (is_preset and res == 0):
                        size = out_size(items[0].GetClipProperty("Resolution"), res if res else RESOLUTIONS[0][1])
                        if size:
                            settings["FormatWidth"], settings["FormatHeight"] = size
                    os.makedirs(c["proxy_dir"], exist_ok=True)
                    if not project.SetRenderSettings(settings):
                        extra = {k: v for k, v in settings.items() if k not in base}
                        project.SetRenderSettings(base)
                        bad = [k for k, v in extra.items() if not project.SetRenderSettings({k: v})]
                        if bad:
                            log("    ⚠️ 這些輸出設定 Resolve 不接受，已略過：%s" % "、".join(bad))
                    jid = project.AddRenderJob()
                    if jid:
                        kept.add(jid); touched.add(key[:2])
                        job_ids.append(jid)
                        covered.update(cc["key"] for cc in sp["cards"])
                        log("🚀 輸出工作：%s%s%s → %s" % (tl.GetName(), "（%s）" % "、".join(sp["names"]) if rng else "",
                                                      "（只輸出缺的 %d 支）" % counts.get(job_rng, n_part) if n_part else "", c["proxy_dir"]))
                    else:
                        log("❌ %s：加入輸出工作失敗" % tl.GetName())
                        issues.append("%s：加入輸出工作失敗" % tl.GetName())
            # 1.25（Sigma 決定）：同一條 timeline、同一個小檔資料夾，這次已經重新排好工作的話，
            # 佇列裡其他還沒輸出（Ready）的舊工作都已被取代：留著的話按「全部輸出」會重複輸出、覆蓋好的小檔，所以刪掉。
            # 只刪這次有排工作的（timeline, 資料夾），別的 timeline、別的資料夾、輸出中或已完成的都不動。
            n_del, del_names = 0, []
            if touched:
                for j in (project.GetRenderJobList() or []):
                    jid = j.get("JobId")
                    k2 = (_tlkey(j.get("TimelineName")), _jkey(j.get("TargetDir")))
                    if not jid or jid in kept or k2 not in touched or job_state(jid) != "Ready":
                        continue
                    if (j.get("RenderMode") or "Individual clips") != "Individual clips":
                        continue   # 1.26：整條串成一個檔（Single clip）的工作不是轉檔小精靈排的，不動
                    try:
                        ok = project.DeleteRenderJob(jid)
                    except Exception:
                        ok = False
                    if ok:
                        n_del += 1
                        del_names.append("%s（%s～%s）" % (k2[0], j.get("MarkIn"), j.get("MarkOut")))
            if n_del:
                log("🗑 佇列裡被取代、還沒輸出的舊工作已刪除 %d 個：%s" % (
                    n_del, "、".join(del_names[:5]) + ("…" if len(del_names) > 5 else "")))
            if n_skip:
                log("⏭ 佇列裡已有相同的工作（還沒輸出），沿用 %d 個" % n_skip)
            if n_have:
                log("⏭ 小檔都已經存在，不重複輸出 %d 個（要換規格重轉：進階設定勾「已有小檔也重新輸出」）" % n_have)
            if n_redo:
                log("🔁 已有小檔也重新輸出：%d 個工作（會覆蓋原本的小檔）" % n_redo)
            nojob = [c["key"] for c in cards if c["key"] not in covered]
            if nojob:
                msg = "有 %d 張卡沒有排到輸出工作：%s" % (len(nojob), "、".join(nojob[:10]) + ("…" if len(nojob) > 10 else ""))
                log("⚠️ " + msg)
                issues.append(msg)
        finally:
            if base_preset:
                try:
                    project.DeleteRenderPreset(base_preset)   # 只是暫用，不留在使用者的預設清單（1.26：出錯也清）
                except Exception:
                    pass
        pm.SaveProject()
        log("💾 已存檔（新增輸出工作 %d 個）" % len(job_ids))
        opts["jobs_pending"] = len(job_ids) + n_skip

    # 5. 直接輸出 + 改檔名
    if opts.get("start_render") and job_ids:
        resolve.OpenPage("deliver")
        project.StartRendering(job_ids, False)
        log("⏳ 輸出中…")
        while project.IsRenderingInProgress():
            time.sleep(3)
        bad = [j for j in job_ids if (project.GetRenderJobStatus(j) or {}).get("JobStatus") != "Complete"]
        log("✅ 輸出完成" if not bad else "⚠️ 有 %d 個工作沒有完成" % len(bad))
        if bad:
            issues.append("有 %d 個輸出工作沒有完成" % len(bad))
        if (opts.get("adv") or {}).get("fixname", True):
            fix_names(cards, log, resolve)
        else:
            log("（進階設定：不自動改回原檔名）")
        if opts.get("check_files_only", True):
            n_wrong = verify_files(cards, log)
        else:
            n_wrong = verify_proxies(resolve, cards, log)
            pm.SaveProject()
            log("💾 已存檔（小檔檢查）")
        if n_wrong:
            issues.append("輸出後檢查：有 %d 支小檔缺少、不完整或和大檔不一致（細節在記錄區）" % n_wrong)

    # 核對：每一步的支數都要對得上，對不上就列出來
    if opts.get("do_import") or opts.get("make_tl"):
        line = "📊 核對：大檔 %d 支｜Media Pool 裡 %d 支" % (n_expected, n_in_pool)
        if opts.get("make_tl"):
            line += "｜timeline 上 %d 支" % n_on_tl
        if opts.get("add_jobs"):
            line += "｜輸出涵蓋 %d／%d 張卡" % (len(covered), len(cards))
        log(line)
        if n_in_pool < n_expected and not any("無法匯入" in x for x in issues):
            issues.append("Media Pool 裡少了 %d 支（%s）" % (
                n_expected - n_in_pool, "沒有勾「建分類夾並匯入」" if not opts.get("do_import") else "匯入失敗"))
    if issues:
        log("⚠️ 需要注意 %d 件事：" % len(issues))
        for x in issues:
            log("    • " + x)
    log("完成，用時 %.0f 秒" % (time.time() - t0))
    return issues


def _pkey(p):
    # macOS 磁碟不分大小寫；檔名的 Unicode 組合形式（NFC／NFD）也可能和 Resolve 回傳的不同
    return unicodedata.normalize("NFC", os.path.normcase(os.path.normpath(p or ""))).lower()


def _jkey(p):
    """1.26：輸出工作的資料夾比對用。和 _pkey 一樣不分大小寫、NFC／NFD，另外解開捷徑（/tmp ↔ /private/tmp）。"""
    if not p:
        return ""
    try:
        p = os.path.realpath(p)
    except Exception:
        pass
    return _pkey(p)


def _tlkey(n):
    return unicodedata.normalize("NFC", n or "")


def project_media_paths(resolve):
    """目前專案 Media Pool 裡所有素材的檔案路徑（比對用的正規化形式）。"""
    out = set()
    try:
        mp = resolve.GetProjectManager().GetCurrentProject().GetMediaPool()
        stack = [mp.GetRootFolder()]
        while stack:
            fo = stack.pop()
            stack.extend(fo.GetSubFolderList() or [])
            for it in fo.GetClipList() or []:
                fp = it.GetClipProperty("File Path")
                if fp:
                    out.add(_pkey(fp))
                    try:
                        out.add(_pkey(os.path.realpath(fp)))
                    except Exception:
                        pass
    except Exception:
        return None
    return out


def mark_imported(cards, paths):
    """每張卡標出已匯入專案的支數與沒匯入的素材清單。paths 為 None（讀不到專案）時不標。"""
    for c in cards:
        if paths is None:
            c.pop("missing", None)
            continue
        c["missing"] = [p for p in c["clips"]
                        if _pkey(p) not in paths and _pkey(os.path.realpath(p)) not in paths]


def missing_report(cards, log, per_card=20):
    """把沒匯入專案的素材列在記錄裡（依卡號分組）。"""
    if not cards or any("missing" not in c for c in cards):
        return
    total = sum(len(c["clips"]) for c in cards)
    miss = [c for c in cards if c["missing"]]
    n = sum(len(c["missing"]) for c in miss)
    if not n:
        log("　✅ 這些素材都已經匯入目前專案")
        return
    if n == total:
        log("　📋 目前專案還沒匯入這些素材（%d 支，%d 張卡）" % (n, len(miss)))
        return
    log("　📋 沒匯入目前專案的素材：%d 支（%d 張卡），已匯入 %d 支" % (n, len(miss), total - n))
    for c in miss:
        names = [os.path.basename(p) for p in c["missing"]]
        if len(names) == len(c["clips"]):
            log("　　%s：整張卡都沒匯入（%d 支）" % (c["key"], len(names)))
        else:
            log("　　%s：%d 支｜%s%s" % (c["key"], len(names), "、".join(names[:per_card]),
                                       "…" if len(names) > per_card else ""))


def clip_frames(item):
    """MediaPoolItem 的長度（影格數）。"""
    try:
        v = item.GetClipProperty("Frames")
        if v not in (None, ""):
            return int(float(v))
    except Exception:
        pass
    try:
        return tc_frames(item.GetClipProperty("Duration"), item.GetClipProperty("FPS"))[0]
    except Exception:
        return None


def _walk_pool(mp):
    stack = [mp.GetRootFolder()]
    while stack:
        fo = stack.pop()
        stack.extend(fo.GetSubFolderList() or [])
        for it in fo.GetClipList() or []:
            yield it


def _atoms(f, start, end):
    pos = start
    while pos + 8 <= end:
        f.seek(pos)
        hdr = f.read(8)
        if len(hdr) < 8:
            return
        size, typ = struct.unpack(">I4s", hdr)
        hl = 8
        if size == 1:
            size = struct.unpack(">Q", f.read(8))[0]
            hl = 16
        elif size == 0:
            size = end - pos
        if size < hl:
            return
        yield typ, pos + hl, pos + size
        pos += size


def _find(f, s, e, path):
    for t, a, b in _atoms(f, s, e):
        if t == path[0]:
            if len(path) == 1:
                yield a, b
            else:
                yield from _find(f, a, b, path[1:])


_FF_CACHE = {}


def file_frames(path):
    """1.32：同一個檔（路徑、大小、修改時間都沒變）只讀一次檔頭，NAS 上按鈕不會變慢。"""
    try:
        st = os.stat(path)
        k = (path, st.st_size, st.st_mtime_ns)
    except Exception:
        return None, None
    if k not in _FF_CACHE:
        if len(_FF_CACHE) > 20000:
            _FF_CACHE.clear()
        _FF_CACHE[k] = _file_frames(path)
    return _FF_CACHE[k]


def _file_frames(path):
    """直接讀 .mov／.mp4 檔頭：回傳（影格數, 幀率）；讀不到回傳 (None, None)。不用 Resolve、不改檔案。
    有多條影像軌（例：封面縮圖軌）時取影格最多的那條；讀到 0 格（例：fragmented MP4）視為讀不到。"""
    best = (None, None)
    try:
        with open(path, "rb") as f:
            size = os.path.getsize(path)
            for ma, mb in _find(f, 0, size, [b"moov"]):
                for ta, tb in _find(f, ma, mb, [b"trak"]):
                    hd = list(_find(f, ta, tb, [b"mdia", b"hdlr"]))
                    if not hd:
                        continue
                    f.seek(hd[0][0] + 8)
                    if f.read(4) != b"vide":
                        continue
                    ts = dur = None
                    for a, b in _find(f, ta, tb, [b"mdia", b"mdhd"]):
                        f.seek(a)
                        ver = f.read(1)[0]
                        f.seek(a + (20 if ver == 1 else 12))
                        ts = struct.unpack(">I", f.read(4))[0]
                        dur = struct.unpack(">Q" if ver == 1 else ">I", f.read(8 if ver == 1 else 4))[0]
                    for a, b in _find(f, ta, tb, [b"mdia", b"minf", b"stbl", b"stts"]):
                        f.seek(a + 4)
                        n = struct.unpack(">I", f.read(4))[0]
                        frames = 0
                        for _ in range(n):
                            cnt, _delta = struct.unpack(">II", f.read(8))
                            frames += cnt
                        fps = (frames * ts / float(dur)) if (ts and dur) else None
                        if frames and frames > (best[0] or 0):
                            best = (frames, round(fps, 3) if fps else None)
    except Exception:
        return None, None
    return best


def file_complete(path):
    """.mov／.mp4 結構是否完整：有索引（moov）和影音資料（mdat），而且這兩種區塊都沒有超出檔案範圍。
    完整回傳 None，否則回傳原因。尾端多出來的非必要資料不算壞檔。"""
    try:
        size = os.path.getsize(path)
        if size == 0:
            return "檔案是空的"
        has_moov = has_mdat = False
        with open(path, "rb") as f:
            pos = 0
            while pos + 8 <= size:
                f.seek(pos)
                asz, typ = struct.unpack(">I4s", f.read(8))
                hl = 8
                if asz == 1:
                    more = f.read(8)
                    if len(more) < 8:
                        if has_moov and has_mdat:
                            break
                        return "檔案不完整（輸出或拷貝可能中斷）"
                    asz = struct.unpack(">Q", more)[0]
                    hl = 16
                elif asz == 0:
                    asz = size - pos
                looks_ok = asz >= hl and all(32 <= ch < 127 or ch == 0xA9 for ch in typ)
                end = pos + asz
                if not looks_ok or (end > size and typ not in (b"moov", b"mdat", b"moof")):
                    if has_moov and has_mdat:
                        break            # 必要的區塊都完整：後面是尾端多餘資料
                    if not looks_ok:
                        return "檔案結構讀不懂（可能損毀）"
                if end > size:
                    return "檔案不完整，少了約 %d%%（輸出或拷貝可能中斷）" % max(1, round((end - size) * 100.0 / end))
                if typ == b"moov":
                    has_moov = True
                elif typ == b"mdat":
                    has_mdat = True
                pos = end
        if not has_moov:
            return "檔案不完整，沒有索引（輸出或拷貝可能中斷）"
        if not has_mdat:
            return "檔案不完整，只有索引、沒有影音資料"
        return None
    except Exception:
        return "讀不到檔案"


def _stem_key(name):
    """比對檔名用：去掉副檔名，不分大小寫，Unicode 統一成 NFC。"""
    return unicodedata.normalize("NFC", os.path.splitext(os.path.basename(name))[0]).lower()


def proxy_index(d):
    """小檔資料夾裡的影片檔：{比對用檔名: 完整路徑}。只算一般檔案（名稱像影片的資料夾不算）；
    同名不同副檔名時取排序第一個；1.26：其中有壞檔（空檔、不完整）時，優先取能用的那個。"""
    files = {}
    if d and os.path.isdir(d):
        try:
            names = sorted(os.listdir(d))
        except OSError:
            return files
        for f in names:
            if f.startswith(".") or os.path.splitext(f)[1].lower() not in VIDEO_EXT:
                continue
            fp = os.path.join(d, f)
            if os.path.isfile(fp):
                k = _stem_key(f)
                if k in files:

                    if proxy_problem(files[k]) and not proxy_problem(fp):
                        files[k] = fp
                else:
                    files[k] = fp
    return files


def find_proxy(key, files, all_keys=()):
    """小檔對應：同名，或同名後面接 Resolve 的 8 位影格後綴（還沒改名的）。
    all_keys＝同一張卡所有大檔的比對用檔名：屬於別支大檔的小檔不能拿來湊。"""
    if key in files:
        return files[key]
    for st, fp in files.items():
        if st in all_keys:
            continue
        if st.startswith(key) and re.fullmatch(r"_?\d{8}", st[len(key):]):
            return fp
    return None


def verify_files(cards, log):
    """只檢查檔案：不匯入、不改名、不建 timeline。比對每支大檔有沒有小檔，.mov／.mp4 再直接讀檔頭比對影格數與幀率。"""
    n_ok = n_bad = n_missing = n_unread = n_broken = 0
    for c in cards:
        files = proxy_index(c.get("proxy_dir"))
        keys = {_stem_key(p) for p in c["clips"]}
        for p in c["clips"]:
            name = os.path.basename(p)
            px = find_proxy(_stem_key(p), files, keys)
            if not px:
                n_missing += 1
                log("    ❌ %s：找不到小檔（%s）" % (name, c["key"]))
                continue
            if os.path.splitext(px)[1].lower() in (".mov", ".mp4", ".m4v"):
                why = file_complete(px)
                if why:
                    n_broken += 1
                    log("    ❌ %s：小檔%s" % (name, why))
                    continue
            sf, sfps = file_frames(p)
            pf, pfps = file_frames(px)
            if sf is None or pf is None:
                n_unread += 1
                continue
            bad = []
            if sf != pf:
                bad.append("長度 %d／%d 格" % (sf, pf))
            if sfps and pfps and abs(sfps - pfps) > 0.01:
                bad.append("幀率 %s／%s" % (sfps, pfps))
            if bad:
                n_bad += 1
                log("    ⚠️ %s：%s（大檔／小檔）" % (name, "、".join(bad)))
            else:
                n_ok += 1
    log("🔎 檔案檢查：一致 %d 支%s%s%s%s" % (
        n_ok, "、不一致 %d 支" % n_bad if n_bad else "", "、小檔不完整 %d 支" % n_broken if n_broken else "",
        "、缺小檔 %d 支" % n_missing if n_missing else "",
        "、只確認有小檔（格式讀不到長度）%d 支" % n_unread if n_unread else ""))
    return n_bad + n_missing + n_broken


def verify_proxies(resolve, cards, log, make_timelines=True):
    """輸出後檢查：每支大檔都有同名小檔，長度、起始時間碼、幀率一致。
    小檔匯入 _Proxy_Check（照大檔來源分層），每張卡建一條「…_小檔對照」timeline：V1 大檔、V2 小檔，對齊同一位置，長度不符的地方打紅色標記。"""
    project = resolve.GetProjectManager().GetCurrentProject()
    mp = project.GetMediaPool()
    pool = {}
    for it in _walk_pool(mp):
        fp = it.GetClipProperty("File Path")
        if fp:
            pool[_pkey(fp)] = it
    root = mp.GetRootFolder()
    n_ok = n_bad = n_missing = n_nosrc = 0
    made = 0
    names = Counter(timeline_name(c) for c in cards)
    for c in cards:
        files = proxy_index(c.get("proxy_dir"))   # 小檔資料夾不存在＝整張卡都缺小檔
        pairs = [(p, files.get(_stem_key(p))) for p in c["clips"]]
        px_keys = {_pkey(px) for _, px in pairs if px}
        # 小檔匯入檢查用的分類夾。之前檢查時匯入過的小檔先移除再重新匯入：
        # 小檔重新輸出過的話，Resolve 還會記著舊檔的長度和時間碼，會誤判不一致
        b = bin_for_under(mp, get_or_make_bin(mp, root, CHECK_BIN), c["parts"])
        tl_name = (timeline_name(c) if names[timeline_name(c)] == 1 else "_".join(c["parts"])) + "_小檔對照"
        old_tl = find_timeline(project, tl_name)
        if old_tl and _in_check_bin(mp, tl_name):
            mp.DeleteTimelines([old_tl])     # 先刪對照 timeline，裡面的小檔才移得掉
        stale = [it for it in (b.GetClipList() or []) if _pkey(it.GetClipProperty("File Path") or "") in px_keys]
        if stale:
            mp.DeleteClips(stale)
            for it in stale:
                pool.pop(_pkey(it.GetClipProperty("File Path") or ""), None)
        need = [px for _, px in pairs if px]
        if need:
            mp.SetCurrentFolder(b)
            for it in mp.ImportMedia(need) or []:
                pool[_pkey(it.GetClipProperty("File Path"))] = it
        rows = []
        for p, px in pairs:
            name = os.path.basename(p)
            si = pool.get(_pkey(p)) or pool.get(_pkey(os.path.realpath(p)))
            pi = (pool.get(_pkey(px)) or pool.get(_pkey(os.path.realpath(px)))) if px else None
            if not px:
                n_missing += 1
                rows.append((si, None, "沒有小檔" if si else "大檔沒在專案裡、也沒有小檔"))
                log("    ❌ %s：找不到小檔" % name)
                continue
            if not pi:
                n_bad += 1
                rows.append((si, None, "小檔無法匯入"))
                log("    ❌ %s：小檔無法匯入 Resolve（可能損毀）" % name)
                continue
            if not si:
                n_nosrc += 1
                rows.append((None, pi, "大檔不在專案"))
                continue
            sf, pf = clip_frames(si), clip_frames(pi)
            stc, ptc = si.GetClipProperty("Start TC"), pi.GetClipProperty("Start TC")
            bad = []
            if sf is not None and pf is not None and sf != pf:
                bad.append("長度 %d／%d 格" % (sf, pf))
            if stc and ptc and stc != ptc:
                bad.append("起始 TC %s／%s" % (stc, ptc))
            try:
                sfps, pfps = float(si.GetClipProperty("FPS")), float(pi.GetClipProperty("FPS"))
                if abs(sfps - pfps) > 0.01:
                    bad.append("幀率 %s／%s" % (sfps, pfps))
            except Exception:
                pass
            if bad:
                n_bad += 1
                log("    ⚠️ %s：%s（大檔／小檔）" % (name, "、".join(bad)))
            else:
                n_ok += 1
            rows.append((si, pi, "、".join(bad)))
        if make_timelines and rows:
            if build_check_timeline(project, mp, c, rows, log, tl_name):
                made += 1
    log("🔎 小檔檢查：一致 %d 支%s%s%s" % (
        n_ok, "、不一致 %d 支" % n_bad if n_bad else "", "、缺小檔 %d 支" % n_missing if n_missing else "",
        "、大檔沒在專案裡無法比對 %d 支" % n_nosrc if n_nosrc else ""))
    if made:
        log("🎞 小檔對照 timeline：%d 條（%s/…，V1 大檔、V2 小檔）" % (made, CHECK_BIN))
    return n_bad + n_missing


def bin_for_under(mp, base, parts):
    b = base
    for n in parts:
        b = get_or_make_bin(mp, b, n)
    return b


def _in_check_bin(mp, tl_name, sub_name="_小檔對照"):
    """這個名稱的 timeline 是不是工具自己建在 _Proxy_Check/_小檔對照（或指定的子 bin）裡的（是才可以刪）。"""
    for fo in mp.GetRootFolder().GetSubFolderList() or []:
        if fo.GetName() != CHECK_BIN:
            continue
        for sub in fo.GetSubFolderList() or []:
            if sub.GetName() == sub_name:
                for it in sub.GetClipList() or []:
                    try:
                        if it.GetName() == tl_name and (it.GetClipProperty("Type") or "").lower() == "timeline":
                            return True
                    except Exception:
                        pass
    return False


def build_check_timeline(project, mp, card, rows, log, name=None):
    """V1 放大檔、V2 放小檔，每組對齊同一個起點，依序排下去；不一致的位置加紅色標記。
    只會刪掉工具自己建的舊對照 timeline；專案裡有同名、但不是工具建的，就換一個名稱。"""
    name = name or (timeline_name(card) + "_小檔對照")
    old = find_timeline(project, name)
    if old and _in_check_bin(mp, name):
        mp.DeleteTimelines([old])
    elif old:
        base, i = name, 2
        while find_timeline(project, name):
            name = "%s_%d" % (base, i)
            i += 1
    tl_bin = bin_for_under(mp, get_or_make_bin(mp, mp.GetRootFolder(), CHECK_BIN), ["_小檔對照"])
    mp.SetCurrentFolder(tl_bin)
    tl = mp.CreateEmptyTimeline(name)
    if not tl:
        log("    ❌ %s：建立對照 timeline 失敗" % name)
        return False
    project.SetCurrentTimeline(tl)
    while tl.GetTrackCount("video") < 2:
        if not tl.AddTrack("video"):
            break
    rec = tl.GetStartFrame()
    for si, pi, note in rows:
        ends = []
        start = rec
        for item, track in ((si, 1), (pi, 2)):
            if not item:
                continue
            fr = clip_frames(item) or 1
            got = mp.AppendToTimeline([{"mediaPoolItem": item, "startFrame": 0, "endFrame": fr - 1,
                                         "trackIndex": track, "recordFrame": rec, "mediaType": 1}]) or []
            for t in got:
                ends.append(t.GetEnd())
        if note:
            try:
                tl.AddMarker(start - tl.GetStartFrame(), "Red", note[:30], note, 1)
            except Exception:
                pass
        rec = max(ends) if ends else rec + 1
    return True


def tc_frames(tc, fps):
    """時間碼 → 影格數，回傳（主要值, 備用值）。Resolve 輸出檔名的 8 位數後綴就是來源起始影格。
    時間碼用分號（;）＝drop-frame，主要值用 drop-frame 算法；用冒號＝一般算法。另一種算法放在備用值。"""
    try:
        parts = [int(x) for x in re.split(r"[:;.,]", str(tc).strip())]
        h, m, sec, f = parts[-4:]
        base = int(round(float(fps)))
    except Exception:
        return None, None
    nominal = (h * 3600 + m * 60 + sec) * base + f
    if base not in (30, 60):
        return nominal, None
    drop = 2 if base == 30 else 4
    mins = h * 60 + m
    df = nominal - drop * (mins - mins // 10)
    return (df, nominal) if ";" in str(tc) else (nominal, df)


def source_start_frames(resolve, paths):
    """從 Media Pool 讀大檔的起始時間碼，換成影格數：{比對用路徑: (主要值, 備用值)}。"""
    want = set()
    for p in paths:
        want.add(_pkey(p))
        want.add(_pkey(os.path.realpath(p)))
    found = {}
    try:
        for it in _walk_pool(resolve.GetProjectManager().GetCurrentProject().GetMediaPool()):
            fp = it.GetClipProperty("File Path")
            if not fp:
                continue
            for k in (_pkey(fp), _pkey(os.path.realpath(fp))):
                if k in want and k not in found:
                    fr = tc_frames(it.GetClipProperty("Start TC"), it.GetClipProperty("FPS"))
                    if fr[0] is not None:
                        found[k] = fr
    except Exception:
        pass
    return found


def fix_names(cards, log, resolve=None):
    """把 Resolve 個別片段輸出的檔名改回大檔原名（C0001_00951840.mov、C000100951840.mov → C0001.mov）。
    規則（寧可不改，也不能改錯）：
    1. 檔名＝某支大檔的原檔名＋（底線）＋剛好 8 位數字，而且只對得上一支大檔，才改。
    2. 大檔在 Media Pool 裡時，那 8 位數字還要等於這支大檔的起始影格。
    3. 檔名開頭不是原檔名（例如套了別的輸出預設）時，用 8 位數字＝起始影格去對，只有唯一一支符合才改。
    不覆蓋已存在的檔案。"""
    n = n_frame = 0
    unmatched = []
    starts = source_start_frames(resolve, [p for c in cards for p in c["clips"]]) if resolve else {}

    def start_of(p):
        return starts.get(_pkey(p)) or starts.get(_pkey(os.path.realpath(p)))

    # 大檔絕對不改名：小檔資料夾如果就是放大檔的資料夾（選錯位置），整張卡略過
    src_files, src_dirs = set(), set()
    for c in cards:
        for p in list(c["clips"]) + list(c.get("skipped") or []):
            for q in {p, os.path.realpath(p)}:
                src_files.add(_pkey(q))
                src_dirs.add(_pkey(os.path.dirname(q)))
    n_guard = 0
    for c in cards:
        d = c.get("proxy_dir")
        if not d or not os.path.isdir(d):
            continue
        if _pkey(d) in src_dirs or _pkey(os.path.realpath(d)) in src_dirs:
            n_guard += 1
            log("⚠️ %s：小檔資料夾裡放的是大檔，沒有整理檔名（請確認小檔資料夾有沒有選錯）" % c["key"])
            continue
        stems, src_of = {}, {}       # 比對用檔名 → 原檔名（不含副檔名）／大檔路徑
        for p in c["clips"]:
            k = _stem_key(p)
            stems[k] = os.path.splitext(os.path.basename(p))[0]
            src_of[k] = p
        by_pri, by_alt = {}, {}
        for k, p in src_of.items():
            fr = start_of(p)
            if fr:
                by_pri.setdefault(fr[0], set()).add(k)
                if fr[1] is not None:
                    by_alt.setdefault(fr[1], set()).add(k)
        for f in sorted(os.listdir(d)):
            ext = os.path.splitext(f)[1]
            if f.startswith(".") or ext.lower() not in VIDEO_EXT:
                continue
            fp = os.path.join(d, f)
            if not os.path.isfile(fp) or _pkey(fp) in src_files or _pkey(os.path.realpath(fp)) in src_files:
                continue             # 資料夾、大檔、指到大檔的捷徑：不動
            k = _stem_key(f)
            if k in stems:
                continue             # 已經是原名
            m = re.search(r"(\d{8})$", k)
            if not m:
                continue             # 不是 Resolve 加後綴的檔
            num = int(m.group(1))
            cands = [s0 for s0 in stems if k.startswith(s0) and re.fullmatch(r"_?\d{8}", k[len(s0):])]
            # 知道起始影格的大檔，數字要對得上才算
            cands = [s0 for s0 in cands if not start_of(src_of[s0]) or num in start_of(src_of[s0])]
            hit = None
            if len(cands) == 1:
                hit = cands[0]
            elif not cands:
                for table in (by_pri, by_alt):
                    got = table.get(num)
                    if got and len(got) == 1:
                        hit = next(iter(got))
                        n_frame += 1
                        break
            if not hit:
                unmatched.append(f)
                continue
            new = os.path.join(d, stems[hit] + ext)
            if (os.path.lexists(new) and os.path.isfile(new) and not os.path.islink(new)
                    and _pkey(new) not in src_files and _pkey(os.path.realpath(new)) not in src_files
                    and proxy_problem(new) and not proxy_problem(fp)):
                # 1.26：原名的檔是壞的（空檔、輸出中斷的半成品），新輸出的是好的：壞檔改成隱藏備份名，再換上好的。
                # 不這樣做的話壞檔一直佔著原名，每次執行都會重轉。
                bad = os.path.join(d, ".壞檔_%s_%s%s" % (stems[hit], time.strftime("%y%m%d%H%M%S"), ext))
                try:
                    _rename_excl(new, bad)
                    log("♻️ %s 是壞檔（%s），已改名成 %s，換上新輸出的小檔" % (
                        os.path.basename(new), proxy_problem(bad) or "不能用", os.path.basename(bad)))
                except OSError as e:
                    log("⚠️ %s 是壞檔，但改不了名（%s），新小檔沒有換上" % (os.path.basename(new), e))
                    continue
            if os.path.lexists(new):
                log("⚠️ 已有 %s，未改名" % os.path.basename(new))
                continue
            try:
                _rename_excl(fp, new)
            except FileExistsError:
                log("⚠️ 已有 %s，未改名" % os.path.basename(new))
                continue
            except OSError as e:
                log("⚠️ %s 改不了名（%s）" % (f, e))
                continue
            n += 1
    log("✏️ 小檔檔名整理：%d 個%s" % (n, "（其中 %d 個用時間碼對回）" % n_frame if n_frame else ""))
    if unmatched:
        log("⚠️ 這些檔案對不到唯一的大檔，沒改名：%s" % "、".join(unmatched[:8]) + ("…" if len(unmatched) > 8 else ""))


# ── 介面 ─────────────────────────────────────────────
def get_resolve():
    g = globals()
    if g.get("resolve"):
        return g["resolve"]
    if g.get("bmd"):
        r = g["bmd"].scriptapp("Resolve")
        if r:
            return r
    import DaVinciResolveScript as dvr
    return dvr.scriptapp("Resolve")


_FU = None  # Resolve 內建的 Fusion 物件，用它的原生對話框選資料夾/檔案


def norm_path(p):
    """接受貼上或從 Finder 拖進來的路徑（file:///…、前後空白、引號、結尾斜線）。"""
    p = (p or "").strip().strip('"').strip("'")
    if p.startswith("file://"):
        from urllib.parse import unquote
        p = unquote(p[7:])
    return p.rstrip("/") if len(p) > 1 else p


def _osascript(script):
    import subprocess
    try:
        return subprocess.run(["osascript", "-e", script], capture_output=True,
                              text=True, timeout=600).stdout.strip()
    except Exception:
        return ""


def pick_dir(prompt, start=""):
    start = start if (start and os.path.isdir(start)) else "/Volumes/"
    if _FU is not None:
        for args in ((start, {"FReqS_Title": prompt}), (start,)):
            try:
                p = _FU.RequestDir(*args)
                if p:
                    return norm_path(str(p))
                return ""  # 使用者按取消
            except Exception:
                continue
    return norm_path(_osascript('tell application "System Events" to activate\n'
                                'POSIX path of (choose folder with prompt "%s")' % prompt))


def pick_file(prompt, start=""):
    start = start if (start and os.path.isdir(start)) else LUT_DIRS[0]
    if _FU is not None:
        for args in ((start, "", {"FReqS_Title": prompt,
                                  "FReqS_Filter": "LUT (*.cube *.3dl *.dat)|*.cube;*.3dl;*.dat"}),
                     (start, "")):
            try:
                p = _FU.RequestFile(*args)
                if p:
                    return norm_path(str(p))
                return ""
            except Exception:
                continue
    return norm_path(_osascript('tell application "System Events" to activate\n'
                                'POSIX path of (choose file with prompt "%s")' % prompt))


def main_ui():
    resolve = get_resolve()
    fu_ = globals().get("fu") or resolve.Fusion()
    bmd_ = globals().get("bmd")
    if bmd_ is None:
        import fusionscript as bmd_
    global _FU
    _FU = fu_
    ui = getattr(fu_, "UIManager", None) if fu_ else None
    if not ui:
        print("轉檔小精靈：這個 Resolve 不支援腳本視窗（需要 DaVinci Resolve Studio）。")
        return
    disp = bmd_.UIDispatcher(ui)
    S = load_settings()
    S.setdefault("cam_lut", {})
    if isinstance(S.get("layout"), dict):
        for _k in LAYOUT:
            LAYOUT[_k].update(S["layout"].get(_k, {}))
            LAYOUT[_k].update({"pat": "{name}", "find": "", "rep": ""})  # 改名功能先拿掉
    if isinstance(S.get("tl_layout"), dict):
        for _k in TL_LAYOUT:
            TL_LAYOUT[_k].update(S["tl_layout"].get(_k, {}))
    if isinstance(S.get("naming"), dict):
        NAMING.update({_k: S["naming"][_k] for _k in DEFAULT_NAMING if _k in S["naming"]})
        if NAMING.get("space") not in dict(SPACES):
            NAMING["space"] = SPACES[0][0]
        if NAMING.get("order") not in dict(ORDERS):
            NAMING["order"] = ORDERS[0][0]
        NAMING["rules"] = str(NAMING.get("rules") or "")
    for _k in ("placed", "tl_names"):      # 記錄壞掉就當作沒有記錄
        if not isinstance(S.get(_k), dict) or not all(isinstance(v, dict) for v in S[_k].values()):
            S[_k] = {}
    state = {"cards": [], "luts": {}, "all_luts": None, "src": "", "stale": "", "plan_sig": None, "nm_open": False}

    project = resolve.GetProjectManager().GetCurrentProject()
    presets = [PRESET_TAG + p for p in (project.GetRenderPresetList() or [])] if project else []

    def row(*w):
        return ui.HGroup({"Weight": 0, "Spacing": 6}, list(w))

    def lbl(t, w=0):
        return ui.Label({"Text": t, "Weight": w, "MinimumSize": [72, 0]})

    win = disp.AddWindow(
        {"ID": "PFWin", "WindowTitle": "轉檔小精靈 %s — Sigma Color Grading" % VERSION,
         "Geometry": [60, 40, 1100, 940]},
        ui.VGroup({"Spacing": 6}, [
            ui.Label({"ID": "NextHint", "Text": "", "Weight": 0, "WordWrap": True, "StyleSheet": "font-size: 14px; color: #f0c674; padding: 4px 0;"}),
            ui.Label({"ID": "Steps", "Text": "", "Weight": 0}),
            ui.Label({"Text": "① 選資料夾", "Weight": 0, "StyleSheet": "font-weight: bold; font-size: 14px; color: #e8a33d; padding-top: 6px;"}),
            row(lbl("原始素材（大檔）"), ui.LineEdit({"ID": "Src", "Text": S.get("src", ""),
                                                     "ToolTip": "攝影機原檔所在的資料夾；選專案資料夾也可以，會自動找 01_Source_Video"}),
                ui.Button({"ID": "BtnSrc", "Text": "選擇…", "Weight": 0,
                           "ToolTip": "用 Finder 選資料夾"})),
            ui.Label({"Text": "　攝影機拷出來的原檔。工具只會讀，不會搬動、改名或刪除。", "Weight": 0}),
            row(lbl("小檔要放哪裡"), ui.LineEdit({"ID": "Dst", "Text": "",
                                                "PlaceholderText": "按右邊「選擇…」；要放在大檔資料夾外面",
                                                "ToolTip": "小檔輸出的位置，不能和大檔資料夾重疊"}),
                ui.Button({"ID": "BtnDst", "Text": "選擇…", "Weight": 0,
                           "ToolTip": "用 Finder 選資料夾"})),
            ui.Label({"Text": "　要放在大檔資料夾外面。每次開啟都要重選，避免放錯專案。", "Weight": 0}),
            row(lbl("要做哪幾天"), ui.ComboBox({"ID": "DateMode", "Weight": 0, "MinimumSize": [110, 0],
                                              "ToolTip": "全部日期、最新一天，或只做指定的日期資料夾"}),
                ui.LineEdit({"ID": "Dates", "PlaceholderText": "選「指定日期」時填日期資料夾名稱，多個用空格分開"}),
                ui.Button({"ID": "BtnScan", "Text": "分析素材", "Weight": 0,
                           "ToolTip": "讀取大檔資料夾，列出每張卡和影片支數；有問題會跳出提醒"})),
            ui.Label({"Text": "② 確認素材　看支數對不對、哪些卡已經做過", "Weight": 0, "StyleSheet": "font-weight: bold; font-size: 14px; color: #e8a33d; padding-top: 6px;"}),
            ui.Tree({"ID": "Tree", "SortingEnabled": False, "Weight": 3,
                     "SelectionMode": "ExtendedSelection",
                     "Events": {"ItemClicked": True, "ItemSelectionChanged": True},
                     "ToolTip": "每張卡一列；可以點選（按住 Cmd 多選）來套用 LUT"}),
            row(ui.Label({"Text": "LUT（先點選卡）", "Weight": 0}),
                ui.LineEdit({"ID": "LutSearch", "PlaceholderText": "搜尋 LUT，例：FX3 709", "Weight": 1,
                             "ToolTip": "打幾個字縮小 LUT 清單，例如 FX3 709"}),
                ui.ComboBox({"ID": "LutCombo", "Weight": 2}),
                ui.Button({"ID": "BtnLutFile", "Text": "瀏覽…", "Weight": 0})),
            row(ui.Label({"Text": "", "Weight": 1}),
                ui.Button({"ID": "BtnLutSel", "Text": "套用到選取的卡", "Weight": 0,
                           "ToolTip": "把選好的 LUT 套到選取的卡，並在 Resolve 調色頁預覽第一支"}),
                ui.Button({"ID": "BtnLutAll", "Text": "全部套用", "Weight": 0,
                           "ToolTip": "把選好的 LUT 套到全部的卡，並在 Resolve 調色頁預覽第一張卡"}),
                ui.Button({"ID": "BtnLutClear", "Text": "選取的卡不加", "Weight": 0,
                           "ToolTip": "讓選取的卡不加 LUT"})),
            ui.Label({"Text": "③ 小檔規格", "Weight": 0, "StyleSheet": "font-weight: bold; font-size: 14px; color: #e8a33d; padding-top: 6px;"}),
            row(lbl("格式"), ui.ComboBox({"ID": "Fmt", "Weight": 2,
                                         "ToolTip": "小檔的檔案格式；剪接用 ProRes 422 Proxy 最穩"}),
                lbl("畫面大小"), ui.ComboBox({"ID": "Res", "Weight": 1,
                                            "ToolTip": "小檔的畫面大小"}),
                ui.Button({"ID": "BtnAdv", "Text": "進階設定…", "Weight": 0,
                           "ToolTip": "聲音、畫質、要做哪些步驟、已有小檔要不要重轉"})),
            ui.Label({"Text": "　平常用 ProRes 422 Proxy、1920×1080 就好。", "Weight": 0}),
            row(lbl("分層方式"), ui.Label({"ID": "LayoutSum", "Text": "", "Weight": 1}),
                ui.Button({"ID": "BtnLayout", "Text": "看預覽／變更分層…", "Weight": 0,
                           "ToolTip": "看 timeline 和小檔資料夾會怎麼分層，需要時再改"})),
            ui.Label({"ID": "LyWarn", "Text": "", "Weight": 0, "MinimumSize": [0, 22]}),
            ui.Label({"Text": "④ 開始做小檔", "Weight": 0, "StyleSheet": "font-weight: bold; font-size: 14px; color: #e8a33d; padding-top: 6px;"}),
            ui.Label({"ID": "RunSum", "Text": "", "Weight": 0, "WordWrap": True, "MinimumSize": [0, 44]}),
            row(ui.CheckBox({"ID": "CkStart", "Text": "排好後直接開始輸出（不勾：排好佇列，由你到 Deliver 按輸出）", "Checked": False,
                             "ToolTip": "不勾的話只排進 Deliver 佇列，你確認後再自己按輸出"})),
            row(ui.Button({"ID": "BtnRun", "Text": "開始做小檔", "Weight": 1, "MinimumSize": [0, 36], "StyleSheet": "QPushButton{background:#c98a2b;color:#1b1b1f;font-weight:bold;font-size:15px;border-radius:4px;min-height:34px;padding:4px;} QPushButton:disabled{background:#3a3a42;color:#80808a;}",
                           "ToolTip": "建資料夾、匯入、建 timeline、排輸出；已經做好的小檔不會重轉"})),
            row(ui.Button({"ID": "BtnCheck", "Text": "檢查小檔", "Weight": 0,
                           "ToolTip": "比對每支小檔和大檔的長度，找出缺少或壞掉的"}),
                ui.CheckBox({"ID": "CkFileOnly", "Text": "快速檢查（只看檔案，不動專案）", "Checked": True, "Weight": 0,
                             "ToolTip": "勾著＝只讀檔案；不勾＝完整檢查，會先整理檔名、匯入小檔並存檔"}),
                ui.Button({"ID": "BtnFix", "Text": "整理小檔檔名", "Weight": 0,
                           "ToolTip": "Resolve 輸出的檔名和原檔不同時，改回原檔名"}),
                ui.Button({"ID": "BtnName", "Text": "改名／整理…", "Weight": 0,
                           "ToolTip": "改小檔資料夾和 timeline 的名稱，或把已建好的小檔搬到新位置"}),
                ui.Label({"Text": "", "Weight": 1}),
                ui.Button({"ID": "BtnUpd", "Text": "檢查更新", "Weight": 0,
                           "ToolTip": "看有沒有新版；有的話會列出改了什麼，按「更新」就好"}),
                ui.Button({"ID": "BtnHelp", "Text": "使用說明", "Weight": 0,
                           "ToolTip": "打開圖文說明書"}),
                ui.Button({"ID": "BtnFaq", "Text": "遇到問題", "Weight": 0,
                           "ToolTip": "看到警示時怎麼處理"}),
                ui.Button({"ID": "BtnClose", "Text": "關閉", "Weight": 0})),
            ui.Label({"Text": "進度與結果", "Weight": 0}),
            ui.TextEdit({"ID": "Log", "ReadOnly": True, "Weight": 2}),
        ]))
    itm = win.GetItems()

    def arow(*w):
        return ui.HGroup({"Weight": 0, "Spacing": 6}, list(w))

    def albl(t):
        return ui.Label({"Text": t, "Weight": 0, "MinimumSize": [80, 0]})

    # 分層設定與預覽：獨立小視窗
    layout_win = disp.AddWindow(
        {"ID": "PFLayout", "WindowTitle": "轉檔小精靈｜分層設定與預覽", "Geometry": [160, 100, 900, 560]},
        ui.VGroup({"Spacing": 6}, [
            ui.Label({"Text": "決定 Media Pool 裡 timeline 怎麼分、硬碟上小檔資料夾怎麼分。一般不用改，維持預設即可。", "Weight": 0}),
            ui.HGroup({"Weight": 1, "Spacing": 14}, [
                # 左：Timeline（Media Pool）
                ui.VGroup({"Weight": 1, "Spacing": 4}, [
                    ui.Label({"Text": "Timeline 分層（Media Pool）　最深的勾選層＝一條 timeline", "Weight": 0}),
                    ui.HGroup({"Weight": 1, "Spacing": 8}, [
                        ui.VGroup({"Weight": 0, "Spacing": 4}, [
                            ui.CheckBox({"ID": "TlDateOn", "Text": "日期層", "Weight": 0}),
                            ui.CheckBox({"ID": "TlCamOn", "Text": "機器層", "Weight": 0}),
                            ui.CheckBox({"ID": "TlCamMerge", "Text": "機器多層合成一層", "Weight": 0}),
                            ui.CheckBox({"ID": "TlCardOn", "Text": "卡號層", "Weight": 0}),
                            ui.Button({"ID": "BtnTlReset", "Text": "恢復預設", "Weight": 0}),
                            ui.Label({"Text": "", "Weight": 1}),
                        ]),
                        ui.TextEdit({"ID": "TlTree", "ReadOnly": True, "Weight": 1,
                                     "MinimumSize": [0, 160], "Text": "先按「分析素材」"}),
                    ]),
                ]),
                # 右：小檔資料夾（硬碟）
                ui.VGroup({"Weight": 1, "Spacing": 4}, [
                    ui.Label({"Text": "小檔資料夾分層（硬碟）", "Weight": 0}),
                    ui.HGroup({"Weight": 1, "Spacing": 8}, [
                        ui.VGroup({"Weight": 0, "Spacing": 4}, [
                            ui.CheckBox({"ID": "LyDateOn", "Text": "日期層", "Weight": 0}),
                            ui.CheckBox({"ID": "LyCamOn", "Text": "機器層", "Weight": 0}),
                            ui.CheckBox({"ID": "LyCamMerge", "Text": "機器多層合成一層", "Weight": 0}),
                            ui.CheckBox({"ID": "LyCardOn", "Text": "卡號層", "Weight": 0}),
                            ui.Button({"ID": "BtnLyReset", "Text": "恢復預設", "Weight": 0}),
                            ui.Label({"Text": "", "Weight": 1}),
                        ]),
                        ui.TextEdit({"ID": "LyTree", "ReadOnly": True, "Weight": 1,
                                     "MinimumSize": [0, 160], "Text": "先按「分析素材」"}),
                    ]),
                ]),
            ]),
            arow(ui.Label({"Text": "", "Weight": 1}), ui.Button({"ID": "BtnLayoutOK", "Text": "完成", "Weight": 0})),
        ]))
    itm.update(layout_win.GetItems())

    # 進階設定：獨立小視窗（不用隱藏元件，避免擋住主視窗點擊）
    adv_win = disp.AddWindow(
        {"ID": "PFAdv", "WindowTitle": "進階設定", "Geometry": [200, 120, 640, 600]},
        ui.VGroup({"Spacing": 8}, [
            ui.Label({"Text": "要做哪些步驟（一般全部勾著）", "Weight": 0, "StyleSheet": "font-weight: bold; color: #e8a33d;"}),
            arow(ui.CheckBox({"ID": "CkDirs", "Text": "建立小檔資料夾", "Checked": True}),
                 ui.CheckBox({"ID": "CkImport", "Text": "建分類夾並匯入大檔", "Checked": True})),
            arow(ui.CheckBox({"ID": "CkTl", "Text": "每張卡建 timeline（含 LUT）", "Checked": True}),
                 ui.CheckBox({"ID": "CkJobs", "Text": "加入 Deliver 輸出佇列", "Checked": True})),
            arow(albl("比例不同時"), ui.ComboBox({"ID": "Fit"})),
            ui.Label({"Text": "聲音與畫質", "Weight": 0, "StyleSheet": "font-weight: bold; color: #e8a33d; padding-top: 6px;"}),
            arow(ui.CheckBox({"ID": "AdvAudio", "Text": "輸出聲音"})),
            arow(albl("聲音軌道"), ui.ComboBox({"ID": "AdvTrack"})),
            arow(albl("聲音格式"), ui.ComboBox({"ID": "AdvACodec"})),
            arow(albl("位元深度"), ui.ComboBox({"ID": "AdvBits"}),
                 ui.Label({"Text": "（Linear PCM 才有）", "Weight": 1})),
            arow(ui.CheckBox({"ID": "AdvNet", "Text": "網路最佳化（.mov/.mp4 邊下載邊播）"})),
            arow(albl("畫質"), ui.ComboBox({"ID": "AdvQ"}),
                 ui.LineEdit({"ID": "AdvRate", "PlaceholderText": "位元率 kb/s"})),
            ui.Label({"Text": "　畫質只對 H.264／H.265 有效", "Weight": 0}),
            arow(albl("資料燒入"), ui.ComboBox({"ID": "AdvBurn"})),
            arow(albl("自訂解析度"), ui.LineEdit({"ID": "AdvW", "PlaceholderText": "寬"}),
                 ui.Label({"Text": "×", "Weight": 0}), ui.LineEdit({"ID": "AdvH", "PlaceholderText": "高"})),
            arow(ui.CheckBox({"ID": "AdvFix", "Text": "輸出完自動把檔名改回原檔名"})),
            arow(ui.CheckBox({"ID": "AdvRedo", "Text": "已有小檔也重新輸出（會覆蓋；換規格重轉時用，關掉視窗後自動取消）"})),
            ui.Label({"Text": "選 Resolve 輸出預設時，只套用自訂解析度和改檔名", "Weight": 0}),
            arow(ui.Label({"Text": "", "Weight": 1}), ui.Button({"ID": "BtnAdvOK", "Text": "完成", "Weight": 0})),
        ]))
    aitm = adv_win.GetItems()
    for k in ("CkDirs", "CkImport", "CkTl", "CkJobs", "Fit"):
        itm[k] = aitm[k]

    # 警示視窗：大檔有問題、有素材沒納入、支數對不上時自動跳出
    warn_win = disp.AddWindow(
        {"ID": "PFWarn", "WindowTitle": "轉檔小精靈｜請注意", "Geometry": [240, 180, 700, 380]},
        ui.VGroup({"Spacing": 8}, [
            ui.Label({"ID": "WarnHead", "Text": "", "Weight": 0}),
            ui.TextEdit({"ID": "WarnText", "ReadOnly": True, "Weight": 1}),
            arow(ui.Label({"Text": "", "Weight": 1}), ui.Button({"ID": "BtnWarnOK", "Text": "知道了", "Weight": 0})),
        ]))
    witm = warn_win.GetItems()

    # 改名／整理：小檔資料夾與 timeline 的改名規則、分層順序；已建好的小檔資料夾照新規則搬過去
    name_win = disp.AddWindow(
        {"ID": "PFName", "WindowTitle": "轉檔小精靈｜改名與整理", "Geometry": [180, 80, 860, 820]},
        ui.VGroup({"Spacing": 6}, [
            ui.Label({"Text": "改名規則（一行一條）。只改小檔資料夾和 timeline 的名稱，大檔不動。", "Weight": 0}),
            ui.Label({"Text": "　A cam -> Acam　　整個名稱一樣才改（不分大小寫）\n"
                              "　cam = Cam　　　　名稱裡有就換（大小寫要一樣；= 後面留空＝刪掉）\n"
                              "　機器: Sony =　　　前面加「日期:」「機器:」「卡號:」只改那一層", "Weight": 0}),
            ui.TextEdit({"ID": "NmRules", "Weight": 2, "MinimumSize": [0, 110]}),
            arow(ui.CheckBox({"ID": "NmDate", "Text": "日期層只留數字（20260402_拍攝 → 20260402）", "Weight": 1})),
            arow(albl("空格"), ui.ComboBox({"ID": "NmSpace", "Weight": 1})),
            arow(albl("分層順序"), ui.ComboBox({"ID": "NmOrder", "Weight": 1})),
            arow(ui.CheckBox({"ID": "NmTl", "Text": "timeline 名稱與分類夾也照改（也會移到新的分類夾）", "Weight": 1})),
            arow(ui.Button({"ID": "BtnNmList", "Text": "列出目前的資料夾名稱", "Weight": 0}),
                 ui.Button({"ID": "BtnNmClear", "Text": "全部恢復原名", "Weight": 0}),
                 ui.Label({"Text": "", "Weight": 1}),
                 ui.Button({"ID": "BtnNmApply", "Text": "套用（主視窗看預覽）", "Weight": 0})),
            ui.Label({"ID": "NmInfo", "Text": "", "Weight": 0, "MinimumSize": [0, 22]}),
            ui.Label({"Text": "已經建好的小檔資料夾：照上面的規則和主視窗的分層，搬到新位置（只搬小檔、不覆蓋）", "Weight": 0}),
            arow(ui.Button({"ID": "BtnNmPlan", "Text": "預覽會怎麼搬", "Weight": 0}),
                 ui.Button({"ID": "BtnNmMove", "Text": "開始整理", "Weight": 0}),
                 ui.Label({"Text": "", "Weight": 1}),
                 ui.Button({"ID": "BtnNmOK", "Text": "完成", "Weight": 0})),
            ui.TextEdit({"ID": "NmPlan", "ReadOnly": True, "Weight": 3}),
        ]))
    nitm = name_win.GetItems()

    # 使用說明／常見問題：獨立視窗
    help_win = disp.AddWindow(
        {"ID": "PFHelp", "WindowTitle": "轉檔小精靈｜使用說明", "Geometry": [220, 120, 760, 680]},
        ui.VGroup({"Spacing": 8}, [
            ui.TextEdit({"ID": "HelpText", "ReadOnly": True, "Weight": 1}),
            arow(ui.Button({"ID": "BtnHelpManual", "Text": "打開圖文說明書", "Weight": 0}),
                 ui.Button({"ID": "BtnHelpUpd", "Text": "檢查更新", "Weight": 0}),
                 ui.Label({"ID": "HelpInfo", "Text": "", "Weight": 1}),
                 ui.Button({"ID": "BtnHelpOK", "Text": "完成", "Weight": 0})),
        ]))
    hitm = help_win.GetItems()

    # 有新版時跳出的視窗
    upd_win = disp.AddWindow(
        {"ID": "PFUpd", "WindowTitle": "轉檔小精靈｜有新版", "Geometry": [260, 200, 620, 400]},
        ui.VGroup({"Spacing": 8}, [
            ui.Label({"ID": "UpdHead", "Text": "", "Weight": 0}),
            ui.TextEdit({"ID": "UpdNotes", "ReadOnly": True, "Weight": 1}),
            arow(ui.Button({"ID": "BtnUpdSkip", "Text": "略過這版", "Weight": 0}),
                 ui.Label({"Text": "", "Weight": 1}),
                 ui.Button({"ID": "BtnUpdLater", "Text": "以後再說", "Weight": 0}),
                 ui.Button({"ID": "BtnUpdGo", "Text": "更新", "Weight": 0})),
        ]))
    uitm = upd_win.GetItems()
    upd = {"info": None, "done": False}

    def show_update(info):
        upd["info"], upd["done"] = info, False
        uitm["UpdHead"].Text = "有新版 %s（目前 %s）。更新前會先備份目前的版本。" % (info["version"], VERSION)
        notes = info.get("notes") or []
        if isinstance(notes, str):
            notes = [notes]
        uitm["UpdNotes"].PlainText = "這版改了什麼：\n" + "\n".join("・" + str(n) for n in notes) if notes else "（沒有更新說明）"
        uitm["BtnUpdGo"].Text = "更新"
        uitm["BtnUpdGo"].Enabled = True
        upd_win.Show()
        try:
            upd_win.Raise()
        except Exception:
            pass

    def run_update_check(force=False):
        """回傳狀態字串；有新版就跳視窗。"""
        st, info = check_update(S, force=force)
        if st in ("latest", "new", "skip"):
            save_settings(S)
        if st == "new":
            log("⬆️ 有新版 %s（目前 %s）" % (info["version"], VERSION))
            show_update(info)
        return st, info

    def on_upd_go(ev):
        if upd["done"]:
            upd_win.Hide()
            return
        uitm["BtnUpdGo"].Enabled = False
        uitm["UpdHead"].Text = "下載並檢查新版中…"
        ok, msg = apply_update(upd["info"], log)
        uitm["UpdHead"].Text = ("✅ " if ok else "❌ ") + msg
        if ok:
            upd["done"] = True
            uitm["BtnUpdGo"].Text = "完成"
        else:
            uitm["BtnUpdGo"].Text = "再試一次"
        uitm["BtnUpdGo"].Enabled = True

    def on_upd_later(ev):
        upd_win.Hide()

    def on_upd_skip(ev):
        if upd["info"]:
            S["upd_skip"] = upd["info"]["version"]
            save_settings(S)
            log("（已略過 %s，之後只在按「檢查更新」時才會再提醒）" % upd["info"]["version"])
        upd_win.Hide()

    def on_help_upd(ev):
        hitm["HelpInfo"].Text = "檢查中…"
        st, info = run_update_check(force=True)
        hitm["HelpInfo"].Text = {"latest": "已是最新版 %s" % VERSION, "new": "有新版 %s" % (info or {}).get("version", ""),
                                 "offline": "連不到更新伺服器，請確認網路"}.get(st, "")

    def on_upd(ev):
        """1.33：主視窗的「檢查更新」。有新版就跳更新視窗；沒有就在記錄區說清楚。"""
        log("🔄 檢查更新中…")
        st, info = run_update_check(force=True)
        if st == "latest":
            log("✅ 已是最新版 %s，不用更新" % VERSION)
        elif st == "offline":
            log("⚠️ 連不到更新伺服器，請確認網路後再按一次「檢查更新」")

    def open_manual():
        """用預設瀏覽器打開圖文說明書；回傳是否成功。"""
        if not os.path.isfile(MANUAL_PATH):
            return False
        try:
            import subprocess
            subprocess.Popen(["open", MANUAL_PATH])
            return True
        except Exception:
            return False

    def show_help(which):
        try:
            if which == "faq":
                help_win.WindowTitle = "轉檔小精靈｜常見問題"
                hitm["HelpText"].HTML = FAQ_HTML
            else:
                help_win.WindowTitle = "轉檔小精靈｜使用說明"
                hitm["HelpText"].HTML = GUIDE_HTML
            hitm["HelpInfo"].Text = ("" if os.path.isfile(MANUAL_PATH)
                                     else "（沒找到圖文說明書，請用 DMG 裡的安裝程式重新安裝）")
            help_win.Show()
            try:
                help_win.Raise()
            except Exception:
                pass
        except Exception as e:
            print("（說明視窗開不起來：%s）" % e)

    def on_help(ev):
        # 有裝圖文說明書就直接開；沒有就顯示精簡版
        if open_manual():
            log("📖 已在瀏覽器打開圖文說明書")
        else:
            show_help("guide")

    def on_faq(ev):
        show_help("faq")

    def on_help_manual(ev):
        if open_manual():
            log("📖 已在瀏覽器打開圖文說明書")
        else:
            hitm["HelpInfo"].Text = "沒找到圖文說明書，請用 DMG 裡的安裝程式重新安裝"

    def on_help_close(ev):
        help_win.Hide()

    def show_warn(head, lines):
        try:
            witm["WarnHead"].Text = head
            witm["WarnText"].PlainText = "\n".join(lines)
            warn_win.Show()
            try:
                warn_win.Raise()
            except Exception:
                pass
        except Exception as e:
            print("（警示視窗開不起來：%s）" % e)

    def on_warn_close(ev):
        warn_win.Hide()

    def log(msg):
        itm["Log"].Append(msg)
        print(msg)

    # 初始值
    itm["DateMode"].AddItems(["全部日期", "最新一天", "指定日期"])
    itm["DateMode"].CurrentText = S.get("date_mode", "全部日期")
    itm["Fmt"].AddItems([f[0] for f in FORMATS] + presets)
    fmt0 = OLD_FMT.get(S.get("fmt"), S.get("fmt"))
    if fmt0 in [f[0] for f in FORMATS] + presets:
        itm["Fmt"].CurrentText = fmt0
    itm["Res"].AddItems([r[0] for r in RESOLUTIONS] + [RES_PRESET])
    res0 = OLD_RES.get(S.get("res"), S.get("res"))
    if res0 in [r[0] for r in RESOLUTIONS] + [RES_PRESET]:
        itm["Res"].CurrentText = res0
    itm["Fit"].AddItems([f[0] for f in FITS])
    if S.get("fit") in [f[0] for f in FITS]:
        itm["Fit"].CurrentText = S["fit"]
    itm["CkFileOnly"].Checked = bool(S.get("check_files_only", True))
    tree = itm["Tree"]
    tree.ColumnCount = 7
    tree.SetHeaderLabels(["卡（大檔資料夾）", "影片支數", "大小 GB", "小檔進度", "已進專案", "LUT", "小檔位置"])
    for i, w in enumerate([240, 65, 65, 170, 70, 170, 230]):
        tree.ColumnWidth[i] = w

    LY = (("date", "Date"), ("cam", "Cam"), ("card", "Card"))

    def load_layout_ui():
        for k, n in LY:
            itm["Ly%sOn" % n].Checked = bool(LAYOUT[k]["on"])
            itm["Tl%sOn" % n].Checked = bool(TL_LAYOUT[k]["on"])
        itm["LyCamMerge"].Checked = bool(LAYOUT["cam"].get("merge"))
        itm["TlCamMerge"].Checked = bool(TL_LAYOUT["cam"].get("merge"))

    def read_layout_ui():
        for k, n in LY:
            # 改名功能先拿掉：每層一律用原名
            LAYOUT[k].update({"on": bool(itm["Ly%sOn" % n].Checked), "pat": "{name}", "find": "", "rep": ""})
            TL_LAYOUT[k]["on"] = bool(itm["Tl%sOn" % n].Checked)
        LAYOUT["cam"]["merge"] = bool(itm["LyCamMerge"].Checked)
        TL_LAYOUT["cam"]["merge"] = bool(itm["TlCamMerge"].Checked)
        S["layout"] = LAYOUT
        S["tl_layout"] = TL_LAYOUT

    STEPS = ("① 選資料夾", "② 分析素材", "③ 確認規格", "④ 開始做小檔")

    def update_guide():
        """1.27 新手版：最上面的「下一步」、步驟條、按鈕能不能按、④ 的執行摘要。只改顯示，不影響任何動作。"""
        try:
            src = norm_path(itm["Src"].Text)
            dst = norm_path(itm["Dst"].Text)
            cards = state["cards"]
            todo_cards = todo_clips = full_cards = all_clips = 0
            for c in cards:
                total = len(c["clips"])
                done = c.get("done", 0) if c.get("proxy_dir") else 0
                all_clips += total
                if done < total:
                    todo_cards += 1
                    todo_clips += total - done
                else:
                    full_cards += 1
            fresh = bool(cards) and state.get("scan_sig") == scan_sig()
            queued = fresh and state.get("queued") and todo_cards and not aitm["AdvRedo"].Checked
            need_dst = bool(itm["CkDirs"].Checked or itm["CkJobs"].Checked)
            if not src:
                step, hint = 1, "① 按「選擇…」選原始素材（大檔）資料夾"
            elif not dst and need_dst:
                step, hint = 1, "① 選小檔要放哪裡（要在大檔資料夾外面）"
            elif not cards:
                step, hint = 2, "② 按「分析素材」，看有哪些卡、幾支影片"
            elif state.get("scan_sig") != scan_sig():
                step, hint = 2, "② 大檔資料夾或日期改過了，按「分析素材」重新分析（直接按「開始做小檔」也會先重新分析）"
            elif state.get("quick_sig") and state.get("stale"):
                step, hint = 3, ("③ 已列出要搬的小檔（見跳出的視窗）。沒問題就再按一次「開始做小檔」：先把小檔搬到正確位置，再接著做小檔。"
                                 "大檔不會動，同名不覆蓋")
            elif state.get("layout_pending") and layout_not_default(LAYOUT):
                step, hint = 3, ("③ 小檔分層不是預設（%s）。確定要這樣放就再按一次「開始做小檔」；"
                                 "要改回：按「看預覽／變更分層…」→ 右邊「恢復預設」→「完成」" % "、".join(layout_not_default(LAYOUT)))
            elif state.get("stale") and layout_not_default(LAYOUT):
                step, hint = 3, ("③ 已做好的小檔放的位置和現在的分層不同，而且分層不是預設：多半是分層被改到了。"
                                 "按「看預覽／變更分層…」→ 右邊「恢復預設」→「完成」")
            elif state.get("stale"):
                step, hint = 3, "③ 有小檔放在舊的位置（分層和當時不同）：按「開始做小檔」，會先列出要搬的小檔，再按一次就搬好並繼續"
            elif queued:
                step, hint = 4, ("④ 輸出工作已經排好：到 Deliver 頁確認佇列，按「Render All」開始輸出"
                                 "（輸出完回來按「分析素材」，清單會更新）")
            elif not todo_cards and not aitm["AdvRedo"].Checked:
                step, hint = 5, "小檔都做好了。之後拷了新的卡，再按「分析素材」→「開始做小檔」就好"
            else:
                step, hint = 3, "③ 確認清單、LUT 和規格，再按最下面的「開始做小檔」"
            itm["NextHint"].Text = ("✅ " if step == 5 else "▶ 下一步：") + hint
            itm["Steps"].Text = "　›　".join(("✓ " + t) if i + 1 < step else ("【%s】" % t if i + 1 == step else t)
                                            for i, t in enumerate(STEPS))
            itm["BtnScan"].Enabled = bool(src)
            # 1.30：要按第二次確認時，按鈕本身就寫清楚（不另外加按鈕）
            if fresh and state.get("quick_sig") and state.get("stale"):
                itm["BtnRun"].Text = "再按一次：先搬好小檔，再開始做小檔"
            elif fresh and state.get("layout_pending") and layout_not_default(LAYOUT):
                itm["BtnRun"].Text = "再按一次：照目前的分層開始做小檔"
            else:
                itm["BtnRun"].Text = "開始做小檔"
            itm["BtnRun"].Enabled = bool(src and (dst or not need_dst))
            if step < 3:
                itm["RunSum"].Text = "按「分析素材」之後，這裡會寫出這次要做什麼。"
                return
            if queued:
                itm["RunSum"].Text = ("已經排進 Deliver 輸出佇列，還沒開始輸出（%d 張卡、%d 支）。"
                                      "到 Deliver 頁按「Render All」；要在這裡直接輸出，勾下面的「排好後直接開始輸出」再按一次。"
                                      % (todo_cards, todo_clips))
                return
            if aitm["AdvRedo"].Checked:
                text = "已勾「已有小檔也重新輸出」：%d 張卡、%d 支會全部重新輸出（覆蓋舊的小檔）。" % (len(cards), all_clips)
            elif not todo_cards:
                itm["RunSum"].Text = ("小檔都做好了，按「開始做小檔」也不會重新輸出。"
                                      "要整批換規格重轉：進階設定勾「已有小檔也重新輸出」。")
                return
            else:
                text = "這次會做：%d 張卡、%d 支" % (todo_cards, todo_clips)
                if full_cards:
                    text += "（%d 張卡已做好，跳過）" % full_cards
                if dst:
                    text += " → %s、%s，放到 %s。" % (itm["Fmt"].CurrentText, itm["Res"].CurrentText,
                                                    os.path.basename(dst.rstrip("/")) or dst)
                else:
                    text += "（這次不輸出小檔）。"
            acts = [t for k, t in (("CkDirs", "建小檔資料夾"), ("CkImport", "匯入大檔"),
                                   ("CkTl", "每張卡建 timeline"), ("CkJobs", "排進 Deliver 輸出佇列"))
                    if itm[k].Checked]
            if acts:
                text += "\n會" + "、".join(acts)
                if itm["CkJobs"].Checked:
                    text += "，排好後直接開始輸出" if itm["CkStart"].Checked else "，排好後由你到 Deliver 按輸出"
                text += "。"
            if dst and itm["CkDirs"].Checked:
                ex = [c for c in cards if c.get("proxy_dir")][:1]
                if ex:
                    odd = layout_not_default(LAYOUT)
                    text += "\n小檔會放在（例）：%s%s" % (
                        os.path.join(os.path.basename(dst.rstrip("/")) or dst, os.path.relpath(ex[0]["proxy_dir"], dst)),
                        "　⚠️ 分層不是預設：" + "、".join(odd) if odd else "　（每台機器、每張卡各一個資料夾）")
            itm["RunSum"].Text = text
        except Exception as e:
            print("（更新提示時出錯：%s）" % e)

    def update_preview():
        if not state["cards"]:
            itm["LyTree"].PlainText = "先按「分析素材」"
            itm["TlTree"].PlainText = "先按「分析素材」"
            itm["LyWarn"].Text = ""
            update_guide()
            return
        dst = norm_path(itm["Dst"].Text)
        itm["LyTree"].PlainText = preview_tree(state["cards"], os.path.basename(dst) if dst else "（小檔資料夾）")
        itm["TlTree"].PlainText = preview_timelines(state["cards"], TL_LAYOUT)
        bad = proxy_conflicts(state["cards"])
        msgs = []
        if bad:
            msgs.append("目前分層會讓 %d 個檔案同名互相覆蓋（例：%s），執行時會擋下" % (len(bad), bad[0]))
        merged = naming_merges(state["cards"])
        if merged:
            msgs.append("改名後有 %d 個資料夾會混進不同卡的小檔，執行和整理都會擋下（例：%s）" % (len(merged), merged[0]))
        odd = layout_not_default(LAYOUT)
        if odd:
            msgs.append("小檔分層不是預設（%s），按右邊「恢復預設」可改回" % "、".join(odd))
        if state.get("stale"):
            msgs.append(state["stale"])
        itm["LyWarn"].Text = ("⚠️ " + "｜".join(msgs)) if msgs else ""
        update_guide()

    def check_stale():
        """有沒有小檔還放在舊位置（和現在的改名／分層設定對不上）。回傳要搬的清單。"""
        state["stale"] = ""
        state["guess_notes"] = []
        dst = norm_path(itm["Dst"].Text)
        if not state["cards"] or not dst or not os.path.isabs(dst) or not os.path.isdir(dst):
            return []
        try:
            moves, notes, _u = plan_reorg(state["cards"], dst, state.get("src", ""), S.get("placed"))
        except Exception as e:
            log("（檢查舊位置時出錯：%s）" % e)
            return []
        # 1.32：有同名小檔但不敢搬（可能是別天的）→ 按「開始做小檔」時先講清楚，不要安靜地重轉一份
        state["guess_notes"] = [n for n in notes if "可能是別天" in n or "分不出是不是這一天" in n]
        if moves:
            state["stale"] = "有 %d 張卡的小檔放在舊位置（共 %d 個），按「開始做小檔」會先把它們搬好" % (
                len(moves), sum(len(m["files"]) for m in moves))
        return moves

    def layout_summary():
        def _fmt(lay):
            parts = []
            if lay["date"].get("on"):
                parts.append("日期")
            if lay["cam"].get("on"):
                parts.append("機器（合成一層）" if lay["cam"].get("merge") else "機器")
            if lay["card"].get("on"):
                parts.append("卡號")
            return " › ".join(parts) if parts else "不分層"
        itm["LayoutSum"].Text = "Timeline：%s　｜　小檔資料夾：%s" % (_fmt(TL_LAYOUT), _fmt(LAYOUT))

    def on_layout(ev):
        read_layout_ui()
        layout_summary()
        state["plan_sig"] = None
        state["layout_ok"] = None
        state["layout_pending"] = False
        state["quick_sig"] = None
        if state["cards"]:
            set_proxy_root(state["cards"], norm_path(itm["Dst"].Text))
            check_stale()
            refresh_tree()

    def on_layout_open(ev):
        layout_win.Show()
        try:
            layout_win.Raise()
        except Exception:
            pass

    def on_layout_close(ev):
        layout_win.Hide()

    # ── 改名／整理 ──
    def load_naming_ui():
        nitm["NmSpace"].AddItems([x[0] for x in SPACES])
        nitm["NmOrder"].AddItems([x[0] for x in ORDERS])
        nitm["NmRules"].PlainText = NAMING.get("rules", "")
        nitm["NmDate"].Checked = bool(NAMING.get("date_digits"))
        nitm["NmSpace"].CurrentText = NAMING["space"]
        nitm["NmOrder"].CurrentText = NAMING["order"]
        nitm["NmTl"].Checked = bool(NAMING.get("tl", True))

    def read_naming_ui():
        NAMING.update({"rules": str(nitm["NmRules"].PlainText or ""), "date_digits": bool(nitm["NmDate"].Checked),
                       "space": nitm["NmSpace"].CurrentText if nitm["NmSpace"].CurrentText in dict(SPACES) else SPACES[0][0],
                       "order": nitm["NmOrder"].CurrentText if nitm["NmOrder"].CurrentText in dict(ORDERS) else ORDERS[0][0],
                       "tl": bool(nitm["NmTl"].Checked)})
        S["naming"] = dict(NAMING)

    def naming_summary():
        if not naming_changes_layout(NAMING):
            itm["BtnName"].Text = "改名／整理…"
            return
        n = len(parse_rules(NAMING.get("rules"))[0])
        bits = (["%d 條規則" % n] if n else []) + (["日期只留數字"] if NAMING.get("date_digits") else [])
        if dict(SPACES).get(NAMING.get("space")) is not None:
            bits.append(NAMING["space"])
        if dict(ORDERS).get(NAMING.get("order")) == "cam":
            bits.append("機器在前")
        itm["BtnName"].Text = "改名／整理…（%s）" % "、".join(bits)

    def on_naming_apply(ev):
        read_naming_ui()
        naming_summary()
        bad_lines = parse_rules(NAMING.get("rules"))[1]
        info = []
        if bad_lines:
            info.append("⚠️ 有 %d 行看不懂、沒有套用：%s" % (len(bad_lines), "；".join(bad_lines[:3])))
        if state["cards"]:
            set_proxy_root(state["cards"], norm_path(itm["Dst"].Text))
            check_stale()
            refresh_tree()
            changed = sum(proxy_rel(c["parts"]) != proxy_rel(c["parts"], naming=None) for c in state["cards"])
            info.append("%d／%d 張卡的小檔位置和原本不同" % (changed, len(state["cards"])))
            conf = proxy_conflicts(state["cards"])
            if conf:
                info.append("⚠️ 會有 %d 個檔案同名互相覆蓋，執行時會擋下" % len(conf))
            if state.get("stale"):
                info.append("已有小檔在舊位置，按下面的「預覽會怎麼搬」")
        else:
            info.append("規則已記下；先在主視窗按「分析素材」才看得到結果")
        nitm["NmInfo"].Text = "｜".join(info)

    def on_name(ev):
        state["nm_open"] = True
        name_win.Show()
        try:
            name_win.Raise()
        except Exception:
            pass

    def on_name_close(ev):
        on_naming_apply(ev)
        state["nm_open"] = False
        name_win.Hide()

    def on_nm_list(ev):
        if not state["cards"]:
            nitm["NmInfo"].Text = "先在主視窗按「分析素材」，才知道有哪些資料夾名稱"
            return
        cur = str(nitm["NmRules"].PlainText or "").rstrip("\n")
        had = {(r, old.lower()) for r, whole, old, _new in parse_rules(cur)[0] if whole}
        add = ["%s: %s -> %s" % (ROLE_LABEL[r], n, n) for r, n in layer_names(state["cards"])
               if (r, unicodedata.normalize("NFC", n).lower()) not in had]
        head = ["# 把 -> 右邊改成想要的名稱；沒改的那幾行不會有作用"] if add and "# 把 -> 右邊" not in cur else []
        nitm["NmRules"].PlainText = "\n".join(([cur] if cur else []) + head + add)
        nitm["NmInfo"].Text = "已列出 %d 個名稱，改好後按「套用」" % len(add)

    def on_nm_clear(ev):
        nitm["NmRules"].PlainText = ""
        nitm["NmTl"].Checked = bool(DEFAULT_NAMING.get("tl", True))   # 1.26：timeline 也一起改回原名
        nitm["NmDate"].Checked = False
        nitm["NmSpace"].CurrentText = SPACES[0][0]
        nitm["NmOrder"].CurrentText = ORDERS[0][0]
        on_naming_apply(ev)

    def nm_prepare():
        """整理前的共同檢查。回傳 (小檔資料夾, moves, notes, unsettled)；不能做時回傳 None。"""
        on_naming_apply(None)
        if not state["cards"]:
            nitm["NmPlan"].PlainText = "先在主視窗選好大檔資料夾和小檔資料夾，按「分析素材」。"
            return None
        if state.get("scan_sig") != scan_sig():   # 1.26：分析之後改過大檔資料夾或日期範圍
            nitm["NmPlan"].PlainText = "主視窗的大檔資料夾或「要做哪幾天」改過了，請先在主視窗按「分析素材」，再回來整理。"
            return None
        dst = norm_path(itm["Dst"].Text)
        if not dst or not os.path.isabs(dst) or not os.path.isdir(dst):
            nitm["NmPlan"].PlainText = "請先在主視窗選好小檔資料夾（要是已經存在的完整路徑）。"
            return None
        conf = proxy_conflicts(state["cards"])
        if conf:
            nitm["NmPlan"].PlainText = "\n".join(
                ["照現在的規則，有 %d 個檔案會同名互相覆蓋，所以不能整理。請調整規則，或在主視窗「看預覽／變更分層…」打開「卡號層」：" % len(conf)]
                + ["　" + b for b in conf[:40]])
            return None
        merged = naming_merges(state["cards"])
        if merged:
            nitm["NmPlan"].PlainText = "\n".join(
                ["照現在的規則，有 %d 個資料夾會混進不同卡的小檔，所以不能整理。請調整改名規則：" % len(merged)]
                + ["　" + b for b in merged[:40]])
            return None
        moves, notes, unsettled = plan_reorg(state["cards"], dst, state.get("src", ""), S.get("placed"))
        return dst, moves, notes, unsettled

    def plan_sig(moves):
        return repr(sorted((a, b) for m in moves for a, b in m["files"]))

    def on_nm_plan(ev):
        got = nm_prepare()
        if not got:
            return
        dst, moves, notes, _u = got
        state["plan_sig"] = plan_sig(moves) if moves else None
        lines = reorg_report(moves, notes, dst)
        if moves:
            lines += ["", "確認沒問題，再按「開始整理」。"]
        nitm["NmPlan"].PlainText = "\n".join(lines)

    def cur_project():
        try:
            return resolve.GetProjectManager().GetCurrentProject()
        except Exception:
            return None

    def tl_book(proj, make=False):
        name = ""
        try:
            name = proj.GetName() if proj else ""
        except Exception:
            pass
        if make:
            return S.setdefault("tl_names", {}).setdefault(name, {})
        return (S.get("tl_names") or {}).get(name, {})

    def tl_prev_names(proj):
        pre = _pkey(state.get("src", "")) + "|"
        return {k[len(pre):]: v for k, v in tl_book(proj).items() if k.startswith(pre)}

    def tl_remember(proj, used):
        if not used:
            return
        book, pre = tl_book(proj, True), _pkey(state.get("src", "")) + "|"
        for gid, name in used.items():
            book[pre + gid] = name

    def render_busy():
        try:
            proj = cur_project()
            return bool(proj and proj.IsRenderingInProgress())
        except Exception:
            return False

    def on_nm_move(ev):
        if render_busy():   # 1.32：輸出中不搬
            msg = "Resolve 正在輸出，這次先不搬：請等輸出結束再整理"
            log("❌ " + msg)
            nitm["NmPlan"].PlainText = msg
            show_warn("還沒整理：Resolve 正在輸出", [msg])
            return
        got = nm_prepare()
        if not got:
            return
        dst, moves, notes, unsettled = got
        if not moves:
            state["plan_sig"] = None
            nitm["NmPlan"].PlainText = "\n".join(reorg_report(moves, notes, dst))
            return
        if state.get("plan_sig") != plan_sig(moves):   # 沒看過這份清單（或設定改過）：先給看，再按一次才動
            state["plan_sig"] = plan_sig(moves)
            nitm["NmPlan"].PlainText = "\n".join(reorg_report(moves, notes, dst)
                                                 + ["", "↑ 請先確認這份清單，沒問題再按一次「開始整理」。"])
            return
        state["plan_sig"] = None
        buf = []

        def log2(msg):
            buf.append(msg)
            log(msg)
        log("📦 開始整理已建好的小檔資料夾（%d 張卡）" % len(moves))
        try:
            n_moved, issues, failed = apply_reorg(moves, dst, log2)
        except Exception as e:
            import traceback
            log("❌ 整理到一半出錯：%s\n%s" % (e, traceback.format_exc()))
            n_moved, issues, failed = 0, ["整理到一半出錯，後面的沒有搬：%s" % e], {m["card"]["key"] for m in moves}
        issues = list(issues) + list(notes)
        # 1.26：小檔資料夾經過捷徑時，Resolve 記的可能是實際路徑：兩種都比
        old_dirs = {k for m in moves for d in m["from"] for k in (_pkey(d), _jkey(d))}

        def _in_old(p):
            return bool(p) and (_pkey(p) in old_dirs or _jkey(p) in old_dirs)
        set_proxy_root(state["cards"], dst)
        remember_places(S, state.get("src", ""), dst, state["cards"], skip=set(failed) | set(unsettled))
        proj = cur_project()
        if proj:
            try:   # 佇列裡還沒輸出的工作如果指向舊資料夾，輸出時會把舊資料夾又建回來
                pend = [j for j in (proj.GetRenderJobList() or [])
                        if _in_old(j.get("TargetDir") or "")
                        and (proj.GetRenderJobStatus(j.get("JobId")) or {}).get("JobStatus") not in ("Complete", "Failed", "Cancelled")]
                if pend:
                    issues.append("輸出佇列裡有 %d 個還沒輸出的工作指向舊資料夾：請到 Deliver 頁刪掉它們，再按「開始做小檔」重新排" % len(pend))
            except Exception:
                pass
            try:   # 之前做完整檢查時匯入專案的小檔，路徑變了會顯示離線
                off = 0
                for fo in [f for f in (proj.GetMediaPool().GetRootFolder().GetSubFolderList() or []) if f.GetName() == CHECK_BIN]:
                    stack = [fo]
                    while stack:
                        cur = stack.pop()
                        stack.extend(cur.GetSubFolderList() or [])
                        off += sum(1 for it in (cur.GetClipList() or [])
                                   if _in_old(os.path.dirname(it.GetClipProperty("File Path") or "")))
                if off:
                    issues.append("專案裡 %s 有 %d 支之前檢查時匯入的小檔會顯示離線：把它們刪掉，再按一次「檢查小檔」即可" % (CHECK_BIN, off))
            except Exception:
                pass
            if NAMING.get("tl", True):
                try:
                    n_tl, used = rename_timelines(proj, state["cards"], TL_LAYOUT, tl_prev_names(proj), log2)
                    tl_remember(proj, used)
                    if n_tl:
                        resolve.GetProjectManager().SaveProject()
                        log2("💾 已存檔（%d 條 timeline 改成新名稱）" % n_tl)
                except Exception as e:
                    issues.append("timeline 改名時出錯（小檔已經搬好）：%s" % e)
        save_settings(S)
        check_stale()
        refresh_tree()
        nitm["NmPlan"].PlainText = "\n".join(buf + ([""] + ["要注意："] + ["　• " + x for x in issues] if issues else []))
        if issues:
            show_warn("整理小檔資料夾：搬了 %d 個，有 %d 件事要注意" % (n_moved, len(issues)), issues)

    def on_tl_reset(ev):
        TL_LAYOUT.clear()
        TL_LAYOUT.update(json.loads(json.dumps(DEFAULT_TL_LAYOUT)))
        load_layout_ui()
        on_layout(ev)
        layout_summary()

    def on_layout_reset(ev):
        LAYOUT.clear()
        LAYOUT.update(json.loads(json.dumps(DEFAULT_LAYOUT)))
        load_layout_ui()
        on_layout(ev)
        layout_summary()

    ADV = dict(DEFAULT_ADV, **(S.get("adv") or {}))

    def load_adv():
        aitm["AdvBits"].AddItems(["24", "16", "32"])
        aitm["AdvTrack"].AddItems([t[0] for t in ATRACKS])
        aitm["AdvACodec"].AddItems([t[0] for t in AUDIO_CODECS])
        aitm["AdvTrack"].CurrentText = ADV["atrack"] if ADV["atrack"] in dict(ATRACKS) else ATRACKS[0][0]
        aitm["AdvACodec"].CurrentText = ADV["acodec"] if ADV["acodec"] in dict(AUDIO_CODECS) else AUDIO_CODECS[0][0]
        aitm["AdvQ"].AddItems(list(QUALITY) + ["指定位元率"])
        aitm["AdvBurn"].AddItems(list(BURN))
        aitm["AdvAudio"].Checked = bool(ADV["audio"])
        aitm["AdvBits"].CurrentText = str(ADV["bits"])
        aitm["AdvNet"].Checked = bool(ADV["netopt"])
        aitm["AdvQ"].CurrentText = ADV["quality"]
        aitm["AdvRate"].Text = str(ADV["bitrate"])
        aitm["AdvBurn"].CurrentText = ADV["burn"]
        aitm["AdvW"].Text, aitm["AdvH"].Text = str(ADV["w"]), str(ADV["h"])
        aitm["AdvFix"].Checked = bool(ADV["fixname"])
        aitm["AdvRedo"].Checked = False

    def read_adv():
        ADV.update({"audio": bool(aitm["AdvAudio"].Checked), "bits": aitm["AdvBits"].CurrentText,
                    "atrack": aitm["AdvTrack"].CurrentText, "acodec": aitm["AdvACodec"].CurrentText,
                    "netopt": bool(aitm["AdvNet"].Checked), "quality": aitm["AdvQ"].CurrentText,
                    "bitrate": aitm["AdvRate"].Text.strip(), "burn": aitm["AdvBurn"].CurrentText,
                    "w": aitm["AdvW"].Text.strip(), "h": aitm["AdvH"].Text.strip(),
                    "fixname": bool(aitm["AdvFix"].Checked), "redo": bool(aitm["AdvRedo"].Checked)})
        S["adv"] = dict(ADV, redo=False)   # 重新輸出不記在設定檔，下次開啟一定是關的
        return dict(ADV)

    def adv_summary():
        a = read_adv()
        bits = []
        if not all(itm[k].Checked for k in ("CkDirs", "CkImport", "CkTl", "CkJobs")):
            bits.append("只做部分步驟")
        fit_t = itm["Fit"].CurrentText
        if fit_t and fit_t != FITS[0][0]:
            bits.append(fit_t.split()[0])
        if not a["audio"]:
            bits.append("無聲")
        else:
            if a["atrack"] != ATRACKS[0][0]:
                bits.append("立體聲")
            if a["acodec"] != AUDIO_CODECS[0][0]:
                bits.append(a["acodec"])
            if a["bits"] != "24" and dict(AUDIO_CODECS).get(a["acodec"]) != "aac":
                bits.append(a["bits"] + "-bit")
        if a["quality"] != "自動":
            bits.append("畫質 " + (a["bitrate"] + "kb/s" if a["quality"] == "指定位元率" else a["quality"]))
        if a["burn"] != "不燒入":
            bits.append("燒入")
        if a["w"] and a["h"]:
            bits.append("%s×%s" % (a["w"], a["h"]))
        if not a["fixname"]:
            bits.append("不改檔名")
        if a.get("redo"):
            bits.append("已有小檔也重轉")
        itm["BtnAdv"].Text = "進階設定…" + ("（%s）" % "、".join(bits) if bits else "")

    def on_adv(ev):
        adv_win.Show()
        try:
            adv_win.Raise()
        except Exception:
            pass

    def on_adv_close(ev):
        adv_summary()
        adv_win.Hide()
        update_guide()

    def lut_label(k):
        v = state["luts"].get(k, "")
        return os.path.basename(v) if v else "不加"

    def refresh_tree():
        tree.Clear()
        for c in state["cards"]:
            it = tree.NewItem()
            n = len(c["clips"])
            it.Text[0] = c["key"]
            it.Text[1] = str(n)
            it.Text[2] = "%.1f" % (c["size"] / 1e9)
            if not c.get("proxy_dir"):
                it.Text[3] = "—"
            else:
                done = c.get("done", 0)
                if done >= n:
                    it.Text[3] = "✓ 全部做好"
                elif done == 0:
                    it.Text[3] = "還沒做"
                else:
                    it.Text[3] = "缺 %d 支，只補缺的" % (n - done)
            it.Text[4] = ("%d/%d" % (n - len(c["missing"]), n)) if "missing" in c else "—"
            it.Text[5] = lut_label(c["key"])
            it.Text[6] = "/".join(proxy_rel(c["parts"])) or "（直接放在小檔資料夾）"
            tree.AddTopLevelItem(it)
        update_preview()

    def fill_lut_combo(query=""):
        if state["all_luts"] is None:
            state["all_luts"] = list_luts()
        words = [w for w in query.lower().split() if w]
        hits = [l for l in state["all_luts"] if all(w in l.lower() for w in words)]
        itm["LutCombo"].Clear()
        itm["LutCombo"].AddItems(hits[:300] if hits else ["（沒有符合的 LUT）"])

    def on_src(ev):
        p = pick_dir("選擇大檔資料夾（例：1_Video_Source）", norm_path(itm["Src"].Text))
        if p:
            itm["Src"].Text = p

    def on_dst(ev):
        p = pick_dir("選擇小檔資料夾（例：5_Daily_Proxy）", norm_path(itm["Dst"].Text))
        if p:
            itm["Dst"].Text = p
            state["plan_sig"] = None
            if state["cards"]:
                set_proxy_root(state["cards"], p)
                check_stale()
                refresh_tree()
            update_guide()

    def selected_dates(src):
        mode = itm["DateMode"].CurrentText
        if mode == "全部日期":
            return None
        if mode == "指定日期":
            return itm["Dates"].Text.split()
        d = top_dates(src)
        return d[-1:] if d else []

    def scan_sig():
        """1.26：分析時的大檔資料夾和日期範圍。之後介面上改了，就要重新分析才能執行。"""
        src = norm_path(itm["Src"].Text)
        mode = itm["DateMode"].CurrentText
        return (_pkey(src), mode, itm["Dates"].Text.split() if mode == "指定日期" else None)

    def ensure_scanned(ev):
        """還沒分析過，或分析之後改過大檔資料夾／日期範圍：先重新分析。分析不成功回傳 False。"""
        if state["cards"] and state.get("scan_sig") == scan_sig():
            return True
        if state["cards"]:
            log("↻ 大檔資料夾或「要做哪幾天」改過，先重新分析")
        state["cards"], state["scan_sig"] = [], None   # 舊清單不能再用
        on_scan(ev)
        return bool(state["cards"]) and state.get("scan_sig") == scan_sig()

    def on_scan(ev):
        state["scan_sig"] = None
        src = norm_path(itm["Src"].Text)
        real = resolve_source(src)
        if real != src:
            log("↪︎ 自動改讀大檔資料夾：%s" % real)
            src = real
        itm["Src"].Text = src
        if not os.path.isdir(src):
            log("❌ 找不到原始素材（大檔）資料夾：%s。請按「選擇…」重新選，或確認硬碟有接上" % src)
            return
        itm["Dst"].Text = norm_path(itm["Dst"].Text)
        dates = selected_dates(src)
        log("🔍 分析中：%s %s" % (src, "（%s）" % " ".join(dates) if dates else "（全部）"))
        state["cards"] = scan(src, itm["Dst"].Text, dates)
        state["queued"] = False
        state["src"], state["plan_sig"] = src, None
        state["scan_sig"] = scan_sig()
        for c in state["cards"]:
            if c["key"] not in state["luts"]:
                state["luts"][c["key"]] = S["cam_lut"].get(camera_key(c), "")
        mark_imported(state["cards"], project_media_paths(resolve))
        check_stale()
        refresh_tree()
        n = sum(len(c["clips"]) for c in state["cards"])
        gb = sum(c["size"] for c in state["cards"]) / 1e9
        log("　%d 張卡，%d 支，%.1f GB" % (len(state["cards"]), n, gb))
        cams = {}
        for c in state["cards"]:
            k = "/".join(split_roles(c["parts"])[1]) or "（沒有機器層）"
            cams[k] = cams.get(k, 0) + 1
        if cams:
            log("　機器：" + "、".join("%s（%d 張卡）" % kv for kv in sorted(cams.items())))
        if itm["DateMode"].CurrentText != "全部日期":
            log("　※ 目前只讀「%s」，要讀全部請把「要做哪幾天」改成「全部日期」" % itm["DateMode"].CurrentText)
        missing_report(state["cards"], log)
        if state.get("stale"):
            log("　⚠️ " + state["stale"])
        head, lines = scan_report_lines()
        log("　" + head)
        for ln in lines[:40]:
            log("　⚠️ " + ln)
        n_warn = sum(1 for x in LAST_SCAN["problems"] if x["lv"] == "warn")
        if lines:
            show_warn("分析大檔時有 %d 個地方要注意（%s）" % (n_warn, head), lines)
        if not state["cards"]:
            log("⚠️ 沒有找到任何卡：請確認選的是攝影機原檔的資料夾")
        elif lines:
            log("⚠️ 分析完成：%d 張卡、%d 支影片；有 %d 個地方要注意（已跳出視窗）" % (len(state["cards"]), n, n_warn or len(lines)))
        else:
            log("✅ 分析完成：%d 張卡、%d 支影片，沒有發現問題" % (len(state["cards"]), n))

    def chosen_lut():
        t = itm["LutCombo"].CurrentText
        return "" if (not t or t.startswith("（")) else t

    def set_lut(keys, lut):
        for k in keys:
            state["luts"][k] = lut
            c = [x for x in state["cards"] if x["key"] == k]
            if c and camera_key(c[0]):
                S["cam_lut"][camera_key(c[0])] = lut
        refresh_tree()
        # 1.33：順便在 Resolve 主畫面預覽第一張卡（不開新視窗）
        cs = [x for x in state["cards"] if keys and x["key"] == keys[0]]
        if not cs:
            return
        try:
            ok, msg = preview_lut(resolve, cs[0], lut)
        except Exception as e:
            ok, msg = False, "預覽時出錯：%s" % e
        if ok:
            log("🎨 預覽：Resolve 調色頁正在顯示 %s%s。看完回到這裡繼續就好（預覽用的 timeline「%s」不會被輸出）" % (
                msg, "（只預覽第 1 張卡）" if len(keys) > 1 else "", LUT_PREVIEW))
        else:
            log("⚠️ 沒有預覽：" + msg)

    def sel_keys():
        return [it.Text[0] for it in (tree.SelectedItems() or {}).values()]

    def on_lut_sel(ev):
        ks = sel_keys()
        if not ks:
            log("請先在上面清單點選要套用的卡（按住 Cmd 可多選）")
            return
        set_lut(ks, chosen_lut())

    def on_lut_all(ev):
        set_lut([c["key"] for c in state["cards"]], chosen_lut())

    def on_lut_clear(ev):
        set_lut(sel_keys(), "")

    def on_lut_file(ev):
        p = pick_file("選擇 LUT 檔（.cube）")
        if p:
            if state["all_luts"] is None:
                state["all_luts"] = list_luts()
            state["all_luts"].insert(0, p)
            itm["LutSearch"].Text = ""
            fill_lut_combo("")
            itm["LutCombo"].CurrentText = p

    def on_search(ev):
        fill_lut_combo(itm["LutSearch"].Text)

    def on_run(ev):
        state["queued"] = False
        if not ensure_scanned(ev):
            return
        dst = norm_path(itm["Dst"].Text)
        itm["Dst"].Text = dst
        if dst and not os.path.isabs(dst):
            log("❌ 小檔資料夾要是完整路徑，例如 /Volumes/硬碟名稱/專案/5_Daily_Proxy")
            return
        read_layout_ui()
        if state.get("nm_open"):
            read_naming_ui()      # 改名視窗還開著：以視窗裡現在的內容為準
            naming_summary()
        set_proxy_root(state["cards"], dst)
        uses_dirs = bool(itm["CkDirs"].Checked or itm["CkJobs"].Checked)
        inside = proxy_in_source(state["cards"], state.get("src", ""), dst) if (uses_dirs and dst) else []
        if inside:   # 小檔不能放進大檔資料夾裡：會混進相機卡，下次分析還會被當成大檔
            msg = "有 %d 張卡的小檔會被放進大檔資料夾裡面，沒有執行" % len(inside)
            log("❌ " + msg)
            show_warn("還沒執行：" + msg, [
                "小檔資料夾不能和大檔資料夾是同一個，也不能放在大檔資料夾裡面；改名後的位置也不能落在大檔資料夾裡。",
                "請另外選一個小檔資料夾（例如大檔資料夾旁邊的 5_Daily_Proxy），或調整改名規則。", ""]
                + ["　" + k for k in inside[:40]])
            return
        # 1.32：Resolve 正在輸出時，什麼都不搬、不做（以前會先搬小檔才發現在輸出）
        if uses_dirs and render_busy():
            msg = "Resolve 正在輸出，這次先不動：請等輸出結束（或在 Deliver 停止輸出）再按「開始做小檔」"
            log("❌ 沒有做完：" + msg)
            show_warn("還沒執行：Resolve 正在輸出", [msg, "", "輸出中搬動或建立小檔，正在寫的那支可能會壞掉。"])
            return
        # 1.30 防呆：小檔分層不是預設（日期 › 機器 › 卡號）時先擋一次，講清楚會怎麼放，確定了再按一次
        odd = layout_not_default(LAYOUT) if (uses_dirs and dst) else []
        sig = repr((odd, _pkey(dst or "")))
        if odd and state.get("layout_ok") != sig:
            state["layout_ok"] = sig
            ex = [os.path.relpath(c["proxy_dir"], dst) for c in state["cards"][:3] if c.get("proxy_dir")]
            lines = ["小檔資料夾的分層不是預設：" + "、".join(odd) + "。",
                     "這樣做出來的小檔會放在：" + ("、".join(ex) if ex else "（小檔資料夾）") + (" …" if len(state["cards"]) > 3 else ""),
                     "", "平常請用預設（日期 › 機器 › 卡號，每台機器、每張卡各一個資料夾）：",
                     "　按「看預覽／變更分層…」→ 右邊「恢復預設」→「完成」。",
                     "", "如果確定要這樣放，再按一次「開始做小檔」就會照這個分層做。"]
            log("⚠️ 還沒執行：小檔分層不是預設（%s），確定要這樣做請再按一次「開始做小檔」" % "、".join(odd))
            show_warn("請確認：小檔分層不是預設", lines)
            state["layout_pending"] = True
            update_guide()
            return
        state["layout_pending"] = False
        stale = check_stale() if uses_dirs else []
        if stale:   # 小檔還在舊位置就執行，會在新位置重轉一份。1.30：同一個按鈕先列清單、再按一次就搬好並繼續
            sig = plan_sig(stale)
            if layout_not_default(LAYOUT):   # 1.32：分層不是預設時不自動搬（這次事故就是被搬成平鋪），要用的話走「改名／整理…」
                state["quick_sig"] = None
                msg = "有 %d 張卡已經有小檔，放在和現在分層不同的位置。分層不是預設時，不會自動搬小檔。" % len(stale)
                log("❌ 還沒執行：" + msg)
                show_warn("還沒執行：分層不是預設，不自動搬已做好的小檔",
                          [msg, "", "多半是分層被改到了：按「看預覽／變更分層…」→ 右邊「恢復預設」→「完成」，再按「開始做小檔」。",
                           "確定要把已做好的小檔改成現在的分層：請用「改名／整理…」→「預覽會怎麼搬」→「開始整理」。"])
                refresh_tree()
                return
            if not nm_prepare():   # 1.32：有同名衝突等不能搬的原因時，直接跳出來說明（以前原因只寫在沒打開的改名視窗，按鈕會一直循環）
                why = [x for x in str(nitm["NmPlan"].PlainText or "").splitlines() if x.strip()]
                state["quick_sig"] = None
                log("❌ 還沒執行：有小檔放在舊位置，但現在不能自動搬（原因見跳出的視窗）")
                show_warn("還沒執行：舊位置的小檔現在不能自動搬", why + ["", "改法：把分層改回原本的樣子，或照上面的說明調整後再按「開始做小檔」。"])
                refresh_tree()
                return
            if state.get("quick_sig") != sig:
                state["quick_sig"] = sig
                n = sum(len(m["files"]) for m in stale)
                log("⚠️ 還沒執行：" + state["stale"] + "。確認清單後再按一次「開始做小檔」")
                show_warn("有 %d 個小檔放在舊位置：再按一次「開始做小檔」會先搬到現在設定的位置再繼續" % n,
                          reorg_report(stale, [], dst) + ["", "只搬小檔、遇到同名不覆蓋，大檔完全不動。",
                                                         "不想搬的話：把分層改回原本的樣子。"])
                refresh_tree()
                return
            state["quick_sig"] = None
            state["plan_sig"] = sig          # 清單已確認：交給整理流程直接搬
            try:
                warn_win.Hide()
            except Exception:
                pass
            on_nm_move(ev)
            if check_stale():
                log("❌ 還有小檔沒搬好（見跳出的視窗），這次先不做小檔")
                refresh_tree()
                return
            log("✅ 小檔都搬到正確位置了，接著做小檔")
        elif uses_dirs and state.get("guess_notes"):
            gsig = repr((state["guess_notes"], _pkey(dst or "")))
            if state.get("guess_ok") != gsig:   # 1.32：同名小檔不敢搬時，先說一次；確定要重新做再按一次
                state["guess_ok"] = gsig
                log("⚠️ 還沒執行：有同名小檔不確定是不是這幾張卡的，沒有搬。確定要重新做小檔請再按一次「開始做小檔」")
                show_warn("請確認：有同名小檔沒有搬，再按一次會重新做這些小檔",
                          state["guess_notes"][:40] + ["", "再按一次「開始做小檔」：照現在的設定重新做（舊的小檔留在原地，不會刪）。",
                                                      "不想重做：先確認分析的日期、分層是不是原本的樣子。"])
                refresh_tree()
                return
        res_text = itm["Res"].CurrentText
        res = dict(RESOLUTIONS).get(res_text, 0)
        opts = {"make_dirs": itm["CkDirs"].Checked, "do_import": itm["CkImport"].Checked,
                "make_tl": itm["CkTl"].Checked or itm["CkJobs"].Checked,
                "add_jobs": itm["CkJobs"].Checked,
                "start_render": itm["CkJobs"].Checked and itm["CkStart"].Checked,
                "fmt": itm["Fmt"].CurrentText, "res": res, "luts": dict(state["luts"]),
                "fit": dict(FITS).get(itm["Fit"].CurrentText, FITS[0][1]),
                "check_files_only": bool(itm["CkFileOnly"].Checked),
                "adv": read_adv(), "tl_layout": json.loads(json.dumps(TL_LAYOUT)),
                "src": state.get("src", ""), "dst": dst}
        read_layout_ui()
        opts["tl_layout"] = json.loads(json.dumps(TL_LAYOUT))
        proj = cur_project()
        opts["tl_prev"] = tl_prev_names(proj)
        S.update({"src": itm["Src"].Text,
                  "date_mode": itm["DateMode"].CurrentText,
                  "fmt": itm["Fmt"].CurrentText, "res": res_text, "fit": itm["Fit"].CurrentText,
                  "check_files_only": bool(itm["CkFileOnly"].Checked)})
        save_settings(S)
        issues = []
        try:
            issues = run_pipeline(resolve, state["cards"], opts, log) or []
            state["queued"] = bool(opts.get("add_jobs") and not opts.get("start_render") and not opts.get("blocked") and opts.get("jobs_pending", 0) > 0)
        except Exception as e:
            import traceback
            log("❌ 錯誤：%s\n%s" % (e, traceback.format_exc()))
            opts["blocked"] = True
            issues = ["執行到一半出錯，後面的步驟沒有做：%s" % e]
        if issues:
            show_warn("執行後有 %d 件事要注意" % len(issues), issues)
        if uses_dirs:
            remember_places(S, state.get("src", ""), dst, state["cards"])
        tl_remember(proj, opts.get("tl_used"))
        save_settings(S)
        for c in state["cards"]:
            c["done"] = count_done(c)
        mark_imported(state["cards"], project_media_paths(resolve))
        refresh_tree()
        if opts.get("blocked"):
            log("❌ 沒有做完：原因寫在上面（也已跳出視窗），處理好再按一次「開始做小檔」")
        elif issues:
            log("⚠️ 做完了，但有 %d 件事要注意（已跳出視窗）" % len(issues))
        else:
            log("✅ 做完了" + ("　排了輸出工作的話，請到 Deliver 頁確認佇列，按「Render All」開始輸出"
                            if state["queued"] else ""))

    def guard_source(what):
        """小檔資料夾和大檔資料夾重疊時，不做任何會改檔名的事。擋下時回傳 True。"""
        dst = norm_path(itm["Dst"].Text)
        inside = proxy_in_source(state["cards"], state.get("src", ""), dst) if dst else []
        if not inside:
            return False
        msg = "有 %d 張卡的小檔資料夾在大檔資料夾裡面，沒有%s" % (len(inside), what)
        log("❌ " + msg)
        show_warn(msg, ["小檔資料夾不能和大檔資料夾是同一個，也不能放在大檔資料夾裡面（避免動到大檔）。請在大檔資料夾外面另外選一個小檔資料夾。", ""]
                  + ["　" + k for k in inside[:40]])
        return True

    def on_fix(ev):
        if not ensure_scanned(ev):
            return
        dst = norm_path(itm["Dst"].Text)
        if not dst or not os.path.isabs(dst) or not os.path.isdir(dst):
            log("❌ 請先選好小檔資料夾（要是已經存在的完整路徑），才能整理檔名")
            return
        set_proxy_root(state["cards"], dst)
        if guard_source("整理檔名"):
            return
        if check_stale():
            log("⚠️ " + state["stale"])
        fix_names(state["cards"], log, resolve)
        for c in state["cards"]:
            c["done"] = count_done(c)
        refresh_tree()

    def on_check(ev):
        if not ensure_scanned(ev):
            return
        dst = norm_path(itm["Dst"].Text)
        if not dst or not os.path.isabs(dst) or not os.path.isdir(dst):
            log("❌ 請先選好小檔資料夾（要是已經存在的完整路徑），才能檢查")
            return
        set_proxy_root(state["cards"], dst)
        S["check_files_only"] = bool(itm["CkFileOnly"].Checked)
        save_settings(S)
        buf = []
        if check_stale():
            log("⚠️ " + state["stale"] + "（還沒搬之前，這些會被當成「找不到小檔」）")

        def log2(msg):
            buf.append(msg.strip())
            log(msg)
        if itm["CkFileOnly"].Checked:   # 只讀檔案：不改名、不匯入、不建 timeline、不存專案
            n_wrong = verify_files(state["cards"], log2)
            if n_wrong:
                show_warn("檢查小檔：有 %d 支缺少、不完整或和大檔不一致" % n_wrong, buf)
            return
        if guard_source("做完整檢查（會先整理檔名）"):
            return
        fix_names(state["cards"], log, resolve)
        try:
            n_wrong = verify_proxies(resolve, state["cards"], log2)
            resolve.GetProjectManager().SaveProject()
            log("💾 已存檔（小檔檢查）")
            if n_wrong:
                show_warn("檢查小檔：有 %d 支缺少、無法匯入或和大檔不一致" % n_wrong, buf)
        except Exception as e:
            import traceback
            log("❌ 錯誤：%s\n%s" % (e, traceback.format_exc()))
        for c in state["cards"]:
            c["done"] = count_done(c)
        refresh_tree()

    def on_close(ev):
        read_layout_ui()
        read_adv()
        save_settings(S)
        try:
            warn_win.Hide()
            layout_win.Hide()
            adv_win.Hide()
            name_win.Hide()
            help_win.Hide()
            upd_win.Hide()
        except Exception:
            pass
        disp.ExitLoop()

    win.On.BtnSrc.Clicked = on_src
    win.On.BtnDst.Clicked = on_dst
    win.On.BtnScan.Clicked = on_scan
    win.On.BtnLutSel.Clicked = on_lut_sel
    win.On.BtnLutAll.Clicked = on_lut_all
    win.On.BtnLutClear.Clicked = on_lut_clear
    win.On.BtnLutFile.Clicked = on_lut_file
    win.On.LutSearch.TextChanged = on_search
    win.On.BtnRun.Clicked = on_run
    win.On.BtnFix.Clicked = on_fix
    win.On.BtnCheck.Clicked = on_check
    win.On.BtnClose.Clicked = on_close
    win.On.BtnUpd.Clicked = on_upd
    win.On.BtnHelp.Clicked = on_help
    win.On.BtnFaq.Clicked = on_faq
    help_win.On.BtnHelpManual.Clicked = on_help_manual
    help_win.On.BtnHelpOK.Clicked = on_help_close
    help_win.On.PFHelp.Close = on_help_close
    help_win.On.BtnHelpUpd.Clicked = on_help_upd
    upd_win.On.BtnUpdGo.Clicked = on_upd_go
    upd_win.On.BtnUpdLater.Clicked = on_upd_later
    upd_win.On.BtnUpdSkip.Clicked = on_upd_skip
    upd_win.On.PFUpd.Close = on_upd_later
    win.On.BtnAdv.Clicked = on_adv
    adv_win.On.BtnAdvOK.Clicked = on_adv_close
    adv_win.On.PFAdv.Close = on_adv_close
    warn_win.On.BtnWarnOK.Clicked = on_warn_close
    warn_win.On.PFWarn.Close = on_warn_close
    win.On.BtnName.Clicked = on_name
    name_win.On.BtnNmApply.Clicked = on_naming_apply
    name_win.On.BtnNmList.Clicked = on_nm_list
    name_win.On.BtnNmClear.Clicked = on_nm_clear
    name_win.On.BtnNmPlan.Clicked = on_nm_plan
    name_win.On.BtnNmMove.Clicked = on_nm_move
    name_win.On.BtnNmOK.Clicked = on_name_close
    name_win.On.PFName.Close = on_name_close
    win.On.BtnLayout.Clicked = on_layout_open
    layout_win.On.BtnLayoutOK.Clicked = on_layout_close
    layout_win.On.PFLayout.Close = on_layout_close
    for _k, _n in LY:
        setattr(getattr(layout_win.On, "Ly%sOn" % _n), "Clicked", on_layout)
    layout_win.On.LyCamMerge.Clicked = on_layout
    layout_win.On.BtnLyReset.Clicked = on_layout_reset
    win.On.Tree.ItemClicked = lambda ev: update_preview()
    win.On.Tree.ItemSelectionChanged = lambda ev: update_preview()
    win.On.Dst.TextChanged = lambda ev: update_preview()
    win.On.Src.TextChanged = lambda ev: update_guide()
    win.On.DateMode.CurrentIndexChanged = lambda ev: update_guide()
    win.On.Dates.TextChanged = lambda ev: update_guide()
    win.On.Fmt.CurrentIndexChanged = lambda ev: update_guide()
    win.On.Res.CurrentIndexChanged = lambda ev: update_guide()
    win.On.CkStart.Clicked = lambda ev: update_guide()
    for _k, _n in LY:
        setattr(getattr(layout_win.On, "Tl%sOn" % _n), "Clicked", on_layout)
    layout_win.On.TlCamMerge.Clicked = on_layout
    layout_win.On.BtnTlReset.Clicked = on_tl_reset
    win.On.PFWin.Close = on_close

    fill_lut_combo("")
    load_layout_ui()
    layout_summary()
    load_naming_ui()
    naming_summary()
    load_adv()
    adv_summary()
    update_guide()
    state["tree_ready"] = True
    log("轉檔小精靈 %s｜專案：%s" % (VERSION, project.GetName() if project else "（無）"))
    log("照上面 ①→④ 做：選資料夾 → 分析素材 → 確認規格 → 開始做小檔")
    log("（資料夾也可以直接貼上路徑，或從 Finder 拖進欄位）")
    log("第一次用？按「使用說明」看圖文說明；看到警示按「遇到問題」")
    if os.environ.get("PF_UI_SELFTEST"):
        state["h"] = {"scan": on_scan, "layout": on_layout, "reset": on_layout_reset, "tl_reset": on_tl_reset,
                      "layout_open": on_layout_open, "layout_close": on_layout_close, "layout_win": layout_win,
                      "adv": on_adv, "adv_close": on_adv_close, "read_adv": read_adv,
                      "adv_win": adv_win, "aitm": aitm, "check": on_check, "fix": on_fix, "run": on_run,
                      "warn_win": warn_win, "witm": witm, "show_warn": show_warn,
                      "name": on_name, "name_close": on_name_close, "nm_apply": on_naming_apply,
                      "nm_list": on_nm_list, "nm_clear": on_nm_clear, "nm_plan": on_nm_plan,
                      "nm_move": on_nm_move, "name_win": name_win, "nitm": nitm, "S": S,
                      "help": on_help, "faq": on_faq, "help_win": help_win, "hitm": hitm, "show_help": show_help,
                      "upd_check": run_update_check, "upd_go": on_upd_go, "upd_later": on_upd_later,
                      "upd_skip": on_upd_skip, "help_upd": on_help_upd, "upd_win": upd_win, "uitm": uitm, "guide": update_guide,
                      "upd": on_upd, "lut_all": on_lut_all, "lut_sel": on_lut_sel, "lut_clear": on_lut_clear, "set_lut": set_lut}
        return win, itm, disp, state
    win.Show()
    try:
        run_update_check()      # 12 小時內查過就跳過；沒網路不會卡住（最多等幾秒）
    except Exception as e:
        print("（檢查更新時出錯：%s）" % e)
    disp.RunLoop()
    win.Hide()


if not os.environ.get("PF_NO_UI"):
    main_ui()
