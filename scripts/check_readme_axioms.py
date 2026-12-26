#!/usr/bin/env python3
"""Verify README.md contains the verbatim VerifyAxioms.lean output and zero stale claims."""
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
readme = (ROOT / "README.md").read_text(encoding="utf-8")
axioms = (ROOT / "audit_artifacts" / "verify_axioms_output.txt").read_text(encoding="utf-8").strip()

assert axioms in readme, "README.md does not contain verbatim audit_artifacts/verify_axioms_output.txt!"
assert ("0thernes " + "LLC") not in readme, "README.md must not mention unformed entity!"
print("[PASS] README.md verbatim axiom audit parity confirmed.")
