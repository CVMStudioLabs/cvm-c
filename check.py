"""Run the local stages with an external SDK and call across languages twice."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sdk = Path(sys.argv[1]).resolve() / "bin"
example = Path(__file__).parent / "examples/basic"
with tempfile.TemporaryDirectory(prefix="compiler test ") as tmp:
    output = Path(tmp) / "mixed.cvm"
    local = {Path(p).name: Path(p) for p in sys.argv[3:]}
    for name in ("cvmpp", "cvmscan", "cvmparse", "cvmgen", "cvmbasic", "cvmld"):
        shutil.copy2(local.get(name, sdk / name), tmp)
    source = example / "main.bas"
    libraries = ["-lguest"]
    expected = b"42"
    if sys.argv[2] == "1":
        # Installed guest libraries use CVM2. Keep the return-value check.
        legacy = Path(tmp) / "legacy.bas"
        legacy.write_text(source.read_text().replace("    PRINT value", ""))
        source, libraries, expected = legacy, [], b""
    subprocess.run([sdk / "cvmcc", "-mcvm" + sys.argv[2], "-O1", "-g",
                    source, example / "shift.c", *libraries, "-o", output],
                   env=dict(os.environ, CVM_BINDIR=tmp), check=True, timeout=30)
    assert subprocess.check_output([sdk / "cvm", output], timeout=10).strip() == expected
