#!/usr/bin/env bash
# Run in the Lake environment. Load one module at a time to bound memory use.
set -euo pipefail
cd "$(dirname "$0")/.."
for file in ArithmeticalDegrees/*.lean; do
  module="${file%.lean}"
  leanchecker --verbose "${module//\//.}"
done
leanchecker --verbose ArithmeticalSolution
