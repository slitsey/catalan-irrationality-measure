# Planar Laplacian declaration carry

Source is the pinned Tau Ceti revision c30e47e9292789d0adcc1e8e491a42a13bafa15a
(Apache License 2.0, copyright the Tau Ceti contributors; see LICENSE).
Targets: TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub,
TauCeti.WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq (Weyl's lemma) and
TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport. Used by the decay
machine's hard theorem (Uniform/Decay/Machine/Main.lean, gas_decay).

The declaration blocks keep their names, source bodies and notices. Imports are
redirected here with their original public/private visibility. The two
Sobolev/WeakDeriv files add `set_option autoImplicit true` (Tau Ceti builds with
Lean's default; this package sets it to false).

Selection: name references followed through the pinned sources, plus attributed
lemmas and instances about carried definitions. No Tau Ceti module is imported
or compiled. Generator:
outputs/Compatibility programme/lean-refresh-2026-11-26/DECAY-PROOFS/carry_weaklaplacian.py
