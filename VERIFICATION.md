# Local checks for the whole-plane revision

On 26 December 2026 UTC the Lean inputs listed below were matched to a separate build tree. Lake reused unchanged build artifacts. The compiler was Lean 4.37.1 at `6be762c4573d467cf3159beda61a8e74cc269a36`. The manifest pins Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and Tau Ceti at `1380b61ed80fa4ca39f2e3ba4bf679965b632b31`.

| Command | Exit | Observation |
| --- | --- | --- |
| `lake build Gsqg Solution Challenge` | 0 | 13,205 jobs including the independent statement module |
| `lake build` | 0 | 13,201 jobs across both default targets |
| `lake env lean -j1 Validation.lean` | 0 | Applications and 47 axiom reports, including all 34 comparison targets |

The sole deliberate proof holes are in `Challenge.lean`, a separate library. No proof depends on it. The union of the reported axioms was `propext`, `Classical.choice`, `Quot.sound`. The applications include a negative Sobolev order, an affine target, an arbitrary insertion center, exact time 3, a closed ball of radius 1000 and the whole lattice line through a nonprimitive vector.

To identify these exact 1,447 inputs, run the following in the repository root with Python 3. The expected SHA-256 is `bffef0da8eaf59d82fc9c53f82ab97ced24c345a8e46633167854d232973fb11`.

```python
from pathlib import Path
from hashlib import sha256
files = [*Path('.').glob('*.lean'), *Path('Gsqg').rglob('*.lean')]
files += list(map(Path, ['lean-toolchain', 'lake-manifest.json', 'lakefile.toml', 'comparator.json']))
lines = ''.join(sha256(f.read_bytes()).hexdigest() + '  ' + str(f) + '\n' for f in sorted(files))
print(len(files), sha256(lines.encode()).hexdigest())
```

The source and a separate unpacking of the 18-file TeX archive produced identical 134-page PDFs in three passes using pdfTeX 1.40.29, TeX Live 2026, shell escape disabled, `TZ=UTC`, `SOURCE_DATE_EPOCH=1798243200` and `FORCE_SOURCE_DATE=1`. The final log had no unresolved references. The PDF has SHA-256 `2a921d58c6c38679f44cc385bd21132dd31268c11e6120b0c16cb131b9208f27`.

The first comparison of the revision exposed a difference in an automatically named proof of continuity of scalar multiplication in the trajectory derivative. The two sides now use the same named local instance of the standard class. The equation, hypotheses and conclusions are unchanged. With all implicit arguments displayed, the 115 specification declarations, the instance type and the 34 theorem types now print identically in the separate imports of Challenge and Solution.

These results record local compilation and axiom checks. The sandboxed `lake check --paranoid` probe on macOS exited 2 for unavailable Linux namespaces. This record does not assert an independent kernel replay, remote mechanical verdict or editorial review. For the exact commit consult the [workflow runs](https://github.com/x-jn/gsqg-blowup/actions/workflows/preflight.yml).
