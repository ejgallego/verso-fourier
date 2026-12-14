#!/usr/bin/env bash
# Build and render the Blueprint site into _out/site/html-multi, then check it.
set -euo pipefail

lake exe cache get
lake build VersoFourier FourierResources
lake exe vbp build

site=_out/site/html-multi
test -f "$site/index.html"
test -f "$site/-verso-data/blueprint-manifest.json"
test -f "$site/Dependency-Graph/index.html"
test -f "$site/lean-run/backend.js"
