@echo off
chcp 65001 >nul
title Voice game control
cd /d "%~dp0"
set "PY=%~dp0runtime\python\python.exe"
if not exist "%PY%" set "PY=%~dp0.venv\Scripts\python.exe"
if not exist "%PY%" (
  echo Python runtime was not found in this folder.
  pause
  exit /b 1
)
"%PY%" -u voice_games.py %*
if "%~1"=="" (
  echo.
  pause
)
