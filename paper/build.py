"""Build the paper, including its complete Lean source supplement."""

import hashlib
from pathlib import Path
import subprocess
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
SUPPLEMENT = ROOT / ".lake/paper/erdos-66-lean.zip"


def supplement():
    # Include the paper sources too, so extracting the attachment suffices to rebuild it.
    inputs = [
        "LICENSE", "README.md", "Erdos66/Fang/LICENSE", ".github/workflows/palomar.yml",
        "lean-toolchain", "lakefile.toml", "lake-manifest.json",
        "Challenge.lean", "Solution.lean", "Erdos66.lean",
        "comparator.json", "formalization.yaml", "paper/build.py",
        "paper/erdos-66.typ", "paper/figures.typ",
    ]
    inputs.extend(p.relative_to(ROOT).as_posix() for p in (ROOT / "Erdos66").rglob("*.lean"))
    SUPPLEMENT.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(SUPPLEMENT, "w") as archive:
        for name in sorted(inputs):
            info = ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, (ROOT / name).read_bytes(), compress_type=ZIP_DEFLATED)
    return hashlib.sha256(SUPPLEMENT.read_bytes()).hexdigest()


if __name__ == "__main__":
    subprocess.run([
        "typst", "compile", "--root", ".", "--ignore-system-fonts",
        "--pdf-standard", "a-3b", "--creation-timestamp", "1798243200",
        "--input", f"source-digest={supplement()}",
        "paper/erdos-66.typ", "paper/erdos-66.pdf",
    ], cwd=ROOT, check=True)
