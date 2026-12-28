#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
(
  cd lean
  lean --version
  lake build
  lake env lean Audit.lean
  lake env lean --run Replay.lean
)
python3 -B checks/regression.py
python3 -B checks/placement.py
python3 -B checks/averaging.py
python3 -B checks/layers.py
python3 -B checks/transfer.py
python3 -B checks/strengthened.py
python3 -B checks/certificate.py
python3 -B checks/revision.py
python3 -B checks/families.py
python3 -B checks/four_points.py
python3 -B checks/suffix.py
python3 -B checks/pivot.py
python3 -B checks/row_bias.py
