@echo off
chcp 65001 >nul
if not exist "%~dp0files\setup.ps1" (echo 압축을 먼저 풀어 주세요. ZIP 안에서 바로 실행하면 안 됩니다. & pause & exit /b 1)
powershell -NoProfile -ExecutionPolicy Bypass -File "%~dp0files\setup.ps1" off %*
pause
