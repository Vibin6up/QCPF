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
"""Standalone Lean 4.14.0 SPEC_LOCK + pure-kernel axiom verifier & pure-PyTorch SU(2) helpers for QCPF."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path
from typing import Dict, List

REPO_ROOT: Path = Path(__file__).resolve().parent
DEFAULT_LEAN_DIR: Path = REPO_ROOT / "lean" / "QCPFInvariants"

BANNED_LEAN_TOKENS = (
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "extern",
    "implemented_by",
    "native_decide",
    "bv_decide",
    "csimp",
    "opaque",
    "elab",
    "macro",
    "macro_rules",
    "syntax",
    "set_option",
    "partial",
    "initialize",
    "builtin_initialize",
)

BANNED_LEAN_PATTERNS = (
    r"\blocal\s+instance\b",
    r"\battribute\s*\[[^\]]*instance[^\]]*\]",
    r"#eval\b",
    r"\bimport\s+Lean\b",
)

ALLOWED_LEAN_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})


def strip_lean_comments(txt: str) -> str:
    """Strip nested Lean 4 block comments (`/- ... -/`) and line comments (`-- ...`), preserving string literals."""
    out: List[str] = []
    i = 0
    n = len(txt)
    depth = 0
    in_str = False
    while i < n:
        ch = txt[i]
        ch2 = txt[i : i + 2]
        if depth == 0 and in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(txt[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if depth == 0 and ch == '"':
            in_str = True
            out.append(ch)
            i += 1
            continue
        if ch2 == "/-":
            depth += 1
            i += 2
        elif ch2 == "-/" and depth > 0:
            depth -= 1
            i += 2
        elif depth == 0 and ch2 == "--":
            j = txt.find("\n", i)
            i = n if j == -1 else j
        elif depth == 0:
            out.append(ch)
            i += 1
        else:
            i += 1
    return "".join(out)


def _extract_lakefile_roots(target_dir: Path) -> List[str]:
    lf = target_dir / "lakefile.lean"
    if not lf.exists():
        return []
    code = strip_lean_comments(lf.read_text(encoding="utf-8"))
    m = re.search(r"roots\s*:=\s*#\[([^\]]*)\]", code, flags=re.DOTALL)
    if not m:
        return []
    return re.findall(r"`([A-Za-z0-9_]+)", m.group(1))


def verify_spec_lock(
    lean_dir: str | Path | None = None,
    require_theorems: bool = True,
    require_olean: bool = False,
) -> Dict[str, object]:
    """Verify Lean 4.14.0 SPEC_LOCK.json digests, banned tokens, roots, theorems & .olean mtimes."""
    target_dir = DEFAULT_LEAN_DIR if lean_dir is None else Path(lean_dir)
    lock_path = target_dir / "SPEC_LOCK.json"
    if not lock_path.exists():
        return {"ok": False, "reason": "SPEC_LOCK.json missing"}
    lock = json.loads(lock_path.read_text(encoding="utf-8"))
    files_map = lock.get("files", {})
    theorems_map = lock.get("theorems", {})
    if set(files_map.keys()) != set(theorems_map.keys()):
        return {"ok": False, "reason": "files/theorems key mismatch in SPEC_LOCK.json"}

    lake_roots = _extract_lakefile_roots(target_dir)
    if not lake_roots:
        return {"ok": False, "reason": "lakefile.lean missing or defines no roots"}
    expected_roots = {fn.replace(".lean", "") for fn in files_map.keys()}
    if set(lake_roots) != expected_roots:
        return {
            "ok": False,
            "reason": f"lakefile roots mismatch: extra={sorted(set(lake_roots) - expected_roots)} missing={sorted(expected_roots - set(lake_roots))}",
        }

    # Verify meta_files (lakefile.lean & lean-toolchain) digests & ban custom elaborator args
    meta_files = lock.get("meta_files")
    if not isinstance(meta_files, dict):
        return {"ok": False, "reason": "missing meta_files dictionary in SPEC_LOCK.json"}
    exp_ver = str(lock.get("lean_version", "")).strip()
    for mname in ("lakefile.lean", "lean-toolchain"):
        mp = target_dir / mname
        if not mp.exists():
            return {"ok": False, "reason": f"missing {mname}"}
        if mname not in meta_files:
            return {"ok": False, "reason": f"unlocked {mname}"}
        msha = hashlib.sha256(mp.read_bytes()).hexdigest()
        if msha != meta_files[mname]:
            return {"ok": False, "reason": f"SHA-256 mismatch on {mname}"}
        if mname == "lean-toolchain" and exp_ver:
            tc_txt = mp.read_text(encoding="utf-8").strip()
            if tc_txt != exp_ver and not tc_txt.endswith(f":{exp_ver}") and not tc_txt.endswith(f":v{exp_ver}"):
                return {"ok": False, "reason": f"lean-toolchain ({tc_txt}) disagrees with lean_version ({exp_ver})"}
    lf_code = strip_lean_comments((target_dir / "lakefile.lean").read_text(encoding="utf-8"))
    for banned in BANNED_LEAN_TOKENS:
        if re.search(rf"\b{banned}\b", lf_code):
            return {"ok": False, "reason": f"banned token '{banned}' in lakefile.lean"}
    for pat in BANNED_LEAN_PATTERNS:
        if re.search(pat, lf_code):
            return {"ok": False, "reason": f"banned pattern '{pat}' in lakefile.lean"}
    if "moreLeanArgs" in lf_code:
        return {"ok": False, "reason": "forbidden moreLeanArgs override in lakefile.lean"}

    total_theorems = 0
    for fname, expected_sha in files_map.items():
        fp = target_dir / fname
        if not fp.exists():
            return {"ok": False, "reason": f"missing {fname}"}
        actual = hashlib.sha256(fp.read_bytes()).hexdigest()
        if actual != expected_sha:
            return {"ok": False, "reason": f"SHA-256 mismatch on {fname}"}
        code_only = strip_lean_comments(fp.read_text(encoding="utf-8"))
        for banned in BANNED_LEAN_TOKENS:
            if re.search(rf"\b{banned}\b", code_only):
                return {"ok": False, "reason": f"banned token '{banned}' in {fname}"}
        for pat in BANNED_LEAN_PATTERNS:
            if re.search(pat, code_only):
                return {"ok": False, "reason": f"banned pattern '{pat}' in {fname}"}
        if require_theorems:
            expected_thms = [str(t) for t in theorems_map.get(fname, [])]
            if len(expected_thms) != len(set(expected_thms)):
                return {"ok": False, "reason": f"duplicate theorem entries in {fname}"}
            for tname in expected_thms:
                if not re.search(rf"\btheorem\s+{re.escape(tname)}\b", code_only):
                    return {"ok": False, "reason": f"missing theorem '{tname}' in {fname}"}
                total_theorems += 1
            # Reject unlocked public theorems (including indented, protected, or attributed)
            public_thms = re.findall(
                r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:protected\s+)?theorem\s+([A-Za-z0-9_']+)\b",
                code_only,
            )
            extra = sorted(set(public_thms) - set(expected_thms))
            if extra:
                return {"ok": False, "reason": f"unlocked theorem(s) {extra} in {fname}"}
        if require_olean:
            olean = target_dir / ".lake" / "build" / "lib" / fname.replace(".lean", ".olean")
            if not olean.exists():
                return {"ok": False, "reason": f"missing compiled artifact {olean.name}"}
            if olean.stat().st_mtime + 1e-3 < fp.stat().st_mtime:
                return {"ok": False, "reason": f"stale compiled artifact {olean.name}"}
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


def verify_clean_axioms(lean_dir: str | Path | None = None) -> Dict[str, object]:
    """Run live `#print axioms` on every public theorem in SPEC_LOCK.json via `lake env lean --stdin`."""
    target_dir = DEFAULT_LEAN_DIR if lean_dir is None else Path(lean_dir)
    lake = find_lake()
    if lake is None:
        return {"ok": False, "reason": "lake not installed"}
    lock = json.loads((target_dir / "SPEC_LOCK.json").read_text(encoding="utf-8"))
    theorems_map = lock.get("theorems", {})
    lines: List[str] = []
    expected_count = 0
    for fname in sorted(theorems_map.keys()):
        mod = fname.replace(".lean", "")
        lines.append(f"import {mod}")
    for fname in sorted(theorems_map.keys()):
        mod = fname.replace(".lean", "")
        for tname in theorems_map[fname]:
            lines.append(f"#print axioms QCPF.{mod}.{tname}")
            expected_count += 1
    env = {**os.environ, "PATH": f"{Path(lake).parent}:{os.environ.get('PATH', '')}"}
    proc = subprocess.run(
        [lake, "env", "lean", "--stdin"],
        cwd=str(target_dir),
        env=env,
        input="\n".join(lines) + "\n",
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        return {
            "ok": False,
            "reason": "axiom audit failed",
            "stdout": proc.stdout,
            "stderr": proc.stderr,
        }
    # Normalize Lean's line-wrapping inside `[...]` axiom lists before regex matching.
    merged_lines: List[str] = []
    for raw in proc.stdout.splitlines():
        s = raw.strip()
        if not s:
            continue
        if merged_lines and not s.startswith("'"):
            merged_lines[-1] = merged_lines[-1] + " " + s
        else:
            merged_lines.append(s)

    bad: List[Dict[str, object]] = []
    seen = 0
    for line in merged_lines:
        m_dep = re.match(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", line)
        m_none = re.match(r"'([^']+)'\s+does not depend on any axioms", line)
        if m_dep:
            seen += 1
            ax = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
            disallowed = [a for a in ax if a not in ALLOWED_LEAN_AXIOMS]
            if disallowed:
                bad.append({"theorem": m_dep.group(1), "disallowed": disallowed})
        elif m_none:
            seen += 1
    if seen != expected_count:
        return {"ok": False, "reason": f"axiom count mismatch: seen={seen} expected={expected_count}"}
    if bad:
        return {"ok": False, "reason": f"disallowed axioms detected: {bad[:5]}", "bad": bad}
    return {"ok": True, "audited_theorems": seen, "allowed_axioms": sorted(ALLOWED_LEAN_AXIOMS)}


def run_lean_lake_build(lean_dir: str | Path | None = None, audit_axioms: bool = True) -> Dict[str, object]:
    """Run offline Lean `lake build`, validate SPEC_LOCK.json + .olean artifacts, and audit axioms."""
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
    res = verify_spec_lock(lean_dir=target_dir, require_theorems=True, require_olean=True)
    if not res.get("ok") or not audit_axioms:
        return res
    ax = verify_clean_axioms(lean_dir=target_dir)
    res["clean_axioms"] = bool(ax.get("ok"))
    res["audited_theorems"] = ax.get("audited_theorems", 0)
    if not ax.get("ok"):
        res["ok"] = False
        res["reason"] = ax.get("reason", "axiom audit failed")
    return res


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


def cayley_rotor_batch(w, max_norm_sq: float | None = None):
    """Zero-SFU SU(2) Cayley rotor from Lie vector w (..., 3), overflow-safe and cone-clampable."""
    import math
    import torch

    w_eff = w
    if max_norm_sq is not None:
        cap = float(max_norm_sq)
        if cap > 0.0:
            # Pre-scale by max absolute component BEFORE squaring so finite large vectors
            # (e.g. [1e20, 0, 0]) never overflow FP32 w^2 -> inf and flip hemisphere to [-1,0,0,0].
            all_fin = torch.isfinite(w_eff).all(dim=-1, keepdim=True)
            m = w_eff.abs().amax(dim=-1, keepdim=True).clamp_min(1.0)
            w_div = torch.where(all_fin, w_eff / m, torch.zeros_like(w_eff))
            norm_scaled = (w_div * w_div).sum(dim=-1, keepdim=True).sqrt()
            rad = math.sqrt(cap)
            over = all_fin & ((norm_scaled * m) > rad)
            w_clamped = w_div * (rad / norm_scaled.clamp_min(1e-18))
            w_eff = torch.where(over, w_clamped, w_eff)
    w2 = (w_eff * w_eff).sum(dim=-1, keepdim=True)
    finite_mask = torch.isfinite(w2) & (w2 < 1e18)
    w2_safe = torch.where(finite_mask, w2, torch.zeros_like(w2))
    inv_d = 1.0 / (1.0 + w2_safe)
    rot_w = torch.where(finite_mask, (1.0 - w2_safe) * inv_d, -torch.ones_like(w2))
    rot_xyz = torch.where(finite_mask, 2.0 * w_eff * inv_d, torch.zeros_like(w_eff))
    return torch.cat([rot_w, rot_xyz], dim=-1)


def cayley_fiber_rotor(t):
    """Zero-SFU right U(1) Hopf fiber rotor from scalar tangent parameter t (...), overflow-safe."""
    import torch

    t2 = t * t
    finite_mask = torch.isfinite(t2) & (t2 < 1e18)
    t2_safe = torch.where(finite_mask, t2, torch.zeros_like(t2))
    inv_d = 1.0 / (1.0 + t2_safe)
    zeros = torch.zeros_like(t)
    rw = torch.where(finite_mask, (1.0 - t2_safe) * inv_d, -torch.ones_like(t2))
    rz = torch.where(finite_mask, 2.0 * t * inv_d, zeros)
    return torch.stack([rw, zeros, zeros, rz], dim=-1)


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
    result = run_lean_lake_build(audit_axioms=True)
    print(json.dumps(result, indent=2))
    raise SystemExit(0 if result.get("ok") else 1)
