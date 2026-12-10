# Lean 4.37 import visibility port

Relay C137 authorized one added import in `Analysis/SpecialFunctions/Gamma/GaussSeries.lean`. The added `import all CatalanCore.Carried.TauCetiGaussSeries` makes the shared Gauss-series helpers available to the existing proofs. The original public import remains in place. The shared module and all proof statements retain their existing contents.

| Source | SHA-256 |
| --- | --- |
| Archived original, also recorded in ARCHIVE-MANIFEST.json | `f80ccd14ba2e3c35f195b96f3ff5398a45d8879f0b5f3c09d9abf75787e838da` |
| Ported source | `8f84858beac5e463be5d37cad836bd4ab68a6eb640f96df6d54bbada50965d55` |
