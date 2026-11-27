$ErrorActionPreference = 'Stop'
$savedPath = $env:PATH
# In the research workspace, reuse the shared toolchain and Lake cache.
# A standalone checkout can use the adjacent pinned toolchain or the Lean on PATH.
$projectRuntime = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot '..\..\缓存与工具'))
$sharedBin = Join-Path $projectRuntime 'toolchains\lean-4.19.0-windows\bin'
$pinnedBin = Join-Path (Split-Path $PSScriptRoot -Parent) 'toolchains\lean-4.19.0-windows\bin'
$lakeOptions = @()
Push-Location (Join-Path $PSScriptRoot 'lean')
try {
    if (Test-Path -LiteralPath (Join-Path $sharedBin 'lean.exe')) {
        $pinnedBin = $sharedBin
        $cacheDir = Join-Path $projectRuntime '构建缓存\walsh64\lake'
        [void][IO.Directory]::CreateDirectory($cacheDir)
        $localConfig = Join-Path $cacheDir 'lakefile.local.toml'
        $buildDir = (Join-Path $cacheDir 'build').Replace('\','/')
        $config = 'buildDir = ' + (ConvertTo-Json -InputObject $buildDir -Compress) +
            [Environment]::NewLine + [IO.File]::ReadAllText((Join-Path $PWD 'lakefile.toml'))
        if (-not (Test-Path -LiteralPath $localConfig) -or [IO.File]::ReadAllText($localConfig) -ne $config) {
            [IO.File]::WriteAllText($localConfig, $config, [Text.UTF8Encoding]::new($false))
        }
        $lakeOptions = @('-f', $localConfig)
    }
    if (Test-Path -LiteralPath (Join-Path $pinnedBin 'lean.exe')) {
        $env:PATH = "$pinnedBin;$savedPath"
    }
    $version = & lean --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.19\.0,') {
        throw 'This project requires Lean 4.19.0; see lean/lean-toolchain.'
    }
    Write-Output $version
    & lake @lakeOptions build
    if ($LASTEXITCODE -ne 0) { throw 'Lean build failed.' }
    $audit = @(& lake @lakeOptions env lean -DwarningAsError=true Audit.lean)
    if ($LASTEXITCODE -ne 0) { throw 'Lean axiom audit failed.' }
    $audit | Write-Output
    $lists = [regex]::Matches(($audit -join "`n"), 'depends on axioms:\s*\[([^\]]*)\]')
    if ($lists.Count -eq 0) { throw 'Expected axiom reports were missing.' }
    foreach ($entry in $lists) {
        foreach ($axiom in $entry.Groups[1].Value.Split(',')) {
            if ($axiom.Trim() -notin @('propext', 'Quot.sound', 'Classical.choice')) {
                throw "Unexpected axiom in audit: $axiom"
            }
        }
    }
} finally {
    Pop-Location
    $env:PATH = $savedPath
}
