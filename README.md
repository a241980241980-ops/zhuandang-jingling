# 轉檔小精靈

DaVinci Resolve Studio 的小檔（proxy）自動化腳本，Sigma Color Grading 製作。原名「小檔資料夾」。

選好攝影機原檔（大檔）的資料夾，自動建好小檔資料夾、匯入 Media Pool、每張卡建一條 timeline、輸出和原檔同名的小檔。大檔一律不會被搬動、改名或刪除。

## 安裝
用「安裝轉檔小精靈.dmg」安裝（向 Sigma Color Grading 索取）。裝好後在 Resolve 打開：Workspace › Scripts › Utility › 轉檔小精靈。

## 自動更新
這個專案是轉檔小精靈的更新來源。工具打開時會讀 `latest.json`，有新版就詢問是否更新；下載後會核對 SHA-256 與版號，才換上新版，舊版備份在 `~/Library/Application Support/SigmaProxyFolders/舊版備份`。

| 檔案 | 用途 |
| --- | --- |
| `latest.json` | 最新版本資訊（版號、改了什麼、檔案雜湊） |
| `zhuandang.py` | 最新版腳本（安裝後檔名為「轉檔小精靈.py」） |
| `manual.html` | 圖文使用說明書 |
