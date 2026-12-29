# Copyright 2026 Michael Rainwater
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Standalone Lean 4.14.0 SPEC_LOCK verifier & pure-PyTorch SU(2) reference helpers for QCPF."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path
from typing import Dict

REPO_ROOT: Path = Path(__file__).resolve().parent
DEFAULT_LEAN_DIR: Path = REPO_ROOT / "lean" / "QCPFInvariants"


def verify_spec_lock(
    lean_dir: str | Path | None = None,
    require_theorems: bool = True,
    require_olean: bool = False,
) -> Dict[str, object]:
    """Verify Lean 4.14.0 SPEC_LOCK.json SHA-256 digests, banned tokens, theorems & .olean builds."""
    target_dir = DEFAULT_LEAN_DIR if lean_dir is None else Path(lean_dir)
    lock_path = target_dir / "SPEC_LOCK.json"
    if not lock_path.exists():
        return {"ok": False, "reason": "SPEC_LOCK.json missing"}
    lock = json.loads(lock_path.read_text(encoding="utf-8"))
    files_map = lock.get("files", {})
    theorems_map = lock.get("theorems", {})
    total_theorems = 0
    for fname, expected_sha in files_map.items():
        fp = target_dir / fname
        if not fp.exists():
            return {"ok": False, "reason": f"missing {fname}"}
        actual = hashlib.sha256(fp.read_bytes()).hexdigest()
        if actual != expected_sha:
            return {"ok": False, "reason": f"SHA-256 mismatch on {fname}"}
        txt = fp.read_text(encoding="utf-8")
        no_block = re.sub(r"/-.*?-/", "", txt, flags=re.DOTALL)
        code_only = re.sub(r"--.*", "", no_block)
        for banned in ("sorry", "admit", "axiom", "unsafe", "extern", "implemented_by"):
            if re.search(rf"\b{banned}\b", code_only):
                return {"ok": False, "reason": f"banned token '{banned}' in {fname}"}
        if require_theorems:
            for tname in theorems_map.get(fname, []):
                if not re.search(rf"\btheorem\s+{re.escape(str(tname))}\b", code_only):
                    return {"ok": False, "reason": f"missing theorem '{tname}' in {fname}"}
                total_theorems += 1
        if require_olean:
            olean = target_dir / ".lake" / "build" / "lib" / fname.replace(".lean", ".olean")
            if not olean.exists():
                return {"ok": False, "reason": f"missing compiled artifact {olean.name}"}
    if set(files_map.keys()) != set(theorems_map.keys()):
        return {"ok": False, "reason": "files/theorems key mismatch in SPEC_LOCK.json"}
    return {
        "ok": True,
        "files": len(files_map),
        "theorems": total_theorems,
        "lean_version": lock.get("lean_version"),
        "mathlib": bool(lock.get("mathlib", False)),
    }


def find_lake() -> str | None:
    found = shutil.which("lake")
    if found:
        return found
    elan = Path.home() / ".elan" / "bin" / "lake"
    return str(elan) if elan.exists() else None


def run_lean_lake_build(lean_dir: str | Path | None = None) -> Dict[str, object]:
    """Run offline Lean `lake build` and validate SPEC_LOCK.json + compiled .olean artifacts."""
    target_dir = DEFAULT_LEAN_DIR if lean_dir is None else Path(lean_dir)
    lake = find_lake()
    if lake is None:
        return {"ok": False, "reason": "lake not installed"}
    env = {**os.environ, "PATH": f"{Path(lake).parent}:{os.environ.get('PATH', '')}"}
    proc = subprocess.run(
        [lake, "build"],
        cwd=str(target_dir),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        return {
            "ok": False,
            "reason": "lake build failed",
            "returncode": proc.returncode,
            "stdout": proc.stdout,
            "stderr": proc.stderr,
        }
    return verify_spec_lock(lean_dir=target_dir, require_theorems=True, require_olean=True)


def quat_mul(a, b):
    """Hamilton quaternion product on trailing dimension (..., 4) ordered (w, x, y, z)."""
    import torch

    aw, ax, ay, az = a.unbind(dim=-1)
    bw, bx, by, bz = b.unbind(dim=-1)
    return torch.stack(
        [
            aw * bw - ax * bx - ay * by - az * bz,
            aw * bx + ax * bw + ay * bz - az * by,
            aw * by - ax * bz + ay * bw + az * bx,
            aw * bz + ax * by - ay * bx + az * bw,
        ],
        dim=-1,
    )


def cayley_rotor_batch(w):
    """Zero-SFU SU(2) Cayley rotor from Lie vector w (..., 3)."""
    import torch

    w2 = (w * w).sum(dim=-1, keepdim=True)
    inv_d = 1.0 / (1.0 + w2)
    return torch.cat([(1.0 - w2) * inv_d, 2.0 * w * inv_d], dim=-1)


def cayley_fiber_rotor(t):
    """Zero-SFU right U(1) Hopf fiber rotor from scalar tangent parameter t (...)."""
    import torch

    t2 = t * t
    inv_d = 1.0 / (1.0 + t2)
    zeros = torch.zeros_like(t)
    return torch.stack([(1.0 - t2) * inv_d, zeros, zeros, 2.0 * t * inv_d], dim=-1)


def hopf_project_s2(q):
    """Hopf fibration projection pi_z: S^3 -> S^2 (demonstrates Z_2 and U(1) erasure)."""
    import torch

    qw, qx, qy, qz = q.unbind(dim=-1)
    return torch.stack(
        [
            2.0 * (qx * qz + qw * qy),
            2.0 * (qy * qz - qw * qx),
            qw * qw - qx * qx - qy * qy + qz * qz,
        ],
        dim=-1,
    )


if __name__ == "__main__":
    result = run_lean_lake_build()
    print(json.dumps(result, indent=2))
    raise SystemExit(0 if result.get("ok") else 1)
