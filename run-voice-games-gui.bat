@echo off
title Voice game control GUI
cd /d "%~dp0"
set "PYW=%~dp0runtime\python\pythonw.exe"
if not exist "%PYW%" set "PYW=%~dp0.venv\Scripts\pythonw.exe"
if not exist "%PYW%" (
  echo Python runtime was not found in this folder.
  pause
  exit /b 1
)
start "" "%PYW%" "%~dp0voice_games_gui.py" %*
