param(
    [string]$Action = "status",
    [string]$Match = "",
    [double]$Wait = 0
)
$ProgressPreference = "SilentlyContinue"
$ErrorActionPreference = "Stop"
try { [Console]::OutputEncoding = [System.Text.Encoding]::UTF8 } catch {}
try {
    Add-Type -AssemblyName System.Runtime.WindowsRuntime
    $asTaskGeneric = @([System.WindowsRuntimeSystemExtensions].GetMethods() | Where-Object {
        $_.Name -eq "AsTask" -and $_.GetParameters().Count -eq 1 -and $_.GetParameters()[0].ParameterType.Name -eq "IAsyncOperation``1"
    })[0]
    if ($null -eq $asTaskGeneric) { Write-Output "NO_WINRT"; exit 5 }
    function Await($WinRtTask, $ResultType) {
        $asTask = $asTaskGeneric.MakeGenericMethod($ResultType)
        $netTask = $asTask.Invoke($null, @($WinRtTask))
        $netTask.Wait(-1) | Out-Null
        return $netTask.Result
    }
    [Windows.Media.Control.GlobalSystemMediaTransportControlsSessionManager, Windows.Media.Control, ContentType=WindowsRuntime] | Out-Null
    $managerType = [Windows.Media.Control.GlobalSystemMediaTransportControlsSessionManager]
    $manager = Await ([Windows.Media.Control.GlobalSystemMediaTransportControlsSessionManager]::RequestAsync()) $managerType

    function Find-Session {
        param($mgr, [string]$pattern)
        $list = @($mgr.GetSessions())
        foreach ($s in $list) {
            $id = [string]$s.SourceAppUserModelId
            if (-not $pattern -or ($id -match $pattern)) { return $s }
        }
        return $null
    }

    $session = Find-Session -mgr $manager -pattern $Match
    $deadline = (Get-Date).AddSeconds([Math]::Max(0, $Wait))
    while ($null -eq $session -and (Get-Date) -lt $deadline) {
        Start-Sleep -Milliseconds 300
        $session = Find-Session -mgr $manager -pattern $Match
    }
    if ($null -eq $session) { Write-Output "NO_SESSION"; exit 3 }

    $status = [string]$session.GetPlaybackInfo().PlaybackStatus
    if ($Action -eq "status") {
        Write-Output ("STATUS " + $status + " APP " + $session.SourceAppUserModelId)
        exit 0
    }
    if ($Action -eq "info") {
        $title = ""
        $artist = ""
        try {
            $propsType = [Windows.Media.Control.GlobalSystemMediaTransportControlsSessionMediaProperties]
            $props = Await ($session.TryGetMediaPropertiesAsync()) $propsType
            $title = [string]$props.Title
            $artist = [string]$props.Artist
        } catch {}
        Write-Output ("INFO " + $status + " | " + $title + " | " + $artist)
        exit 0
    }
    if ($Action -eq "next" -or $Action -eq "prev" -or $Action -eq "previous") {
        $ok = $false
        if ($Action -eq "next") {
            $ok = Await ($session.TrySkipNextAsync()) ([bool])
        } else {
            $ok = Await ($session.TrySkipPreviousAsync()) ([bool])
        }
        Start-Sleep -Milliseconds 500
        $status2 = [string]$session.GetPlaybackInfo().PlaybackStatus
        if ($ok) { Write-Output ("NEXT_OK " + $status2) } else { Write-Output ("NEXT_FAIL " + $status2) }
        exit 0
    }
    if ($Action -eq "play") {
        if ($status -eq "Playing") { Write-Output "PLAYING"; exit 0 }
        $null = Await ($session.TryPlayAsync()) ([bool])
        Start-Sleep -Milliseconds 700
        $status2 = [string]$session.GetPlaybackInfo().PlaybackStatus
        if ($status2 -eq "Playing") { Write-Output "STARTED" } else { Write-Output ("TRIED " + $status2) }
        exit 0
    }
    if ($Action -eq "pause") {
        if ($status -ne "Playing") { Write-Output ("NOT_PLAYING " + $status); exit 0 }
        $null = Await ($session.TryPauseAsync()) ([bool])
        Start-Sleep -Milliseconds 500
        Write-Output ("PAUSED " + [string]$session.GetPlaybackInfo().PlaybackStatus)
        exit 0
    }
    Write-Output ("UNKNOWN_ACTION " + $Action)
    exit 6
} catch {
    Write-Output ("ERROR " + $_.Exception.Message)
    exit 4
}
