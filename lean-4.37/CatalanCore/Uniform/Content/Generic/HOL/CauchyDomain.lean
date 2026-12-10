module

public import CatalanCore.Uniform.Content.Generic.HOL.FrameBridge

@[expose] public section

/-!
# The domain of a Cauchy/Löwner design (ledger entry C07, kind C5)

A Cauchy design `Σ_j c_j (z + s_j)^{-m_j}` read on its alternating frame is defined exactly when
1. its geometry decodes (`FrameGeometry.ofParams`), so a frame exists at every scale; and
2. no active pole sits on a node. The nodes are the integers `t ≥ 0`, and the occupied range grows with the
   scale, so the scale-independent form of `t + s ≠ 0` is that no active shift `s` is a nonpositive integer.
   A term is active when the net coefficient of its `(shift, order)` class is nonzero, so cancelling
   duplicate terms are allowed.

Designs outside this domain have no source pencil: they are not C5 designs. `CauchyScheme.Defined` is
decidable and enters `HolDescription.Covers` (in `Covers`). On it, `frameAt_of_decode` gives the compiled
frame at every scale.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open CatalanCore.Uniform.Content.Generic.UR

/-- The net coefficient of the terms with shift `s` and order `m`. -/
def CauchyScheme.netCoeff (S : CauchyScheme) (s : ℚ) (m : ℕ) : ℚ :=
  ((S.terms.filter fun t => t.1 = s ∧ t.2.1 = m).map fun t => t.2.2).sum

/-- **The domain of a C5 design**: the geometry decodes, and no active shift is a nonpositive integer. -/
def CauchyScheme.Defined (S : CauchyScheme) : Prop :=
  (FrameGeometry.ofParams S.geometry).isSome = true ∧
    ∀ t ∈ S.terms, S.netCoeff t.1 t.2.1 ≠ 0 → ¬ (t.1.den = 1 ∧ t.1 ≤ 0)

instance (S : CauchyScheme) : Decidable S.Defined := by
  unfold CauchyScheme.Defined; infer_instance

/-- The geometry of a compiled Cauchy scheme is the decoded geometry of its parameters. -/
theorem CauchyScheme.compile_cauchyGeometry (S : CauchyScheme) :
    S.compile.cauchyGeometry = FrameGeometry.ofParams S.geometry := by
  simp [CauchyScheme.compile, PointForm.cauchyGeometry, cauchyFrame]

/-- A defined design has a decoded geometry. -/
theorem CauchyScheme.Defined.geometry {S : CauchyScheme} (h : S.Defined) :
    ∃ g, FrameGeometry.ofParams S.geometry = some g :=
  Option.isSome_iff_exists.mp h.1

/-- **The compiled frame at every scale**, for any decoded geometry. -/
theorem CauchyScheme.frameAt_of_decode {K : Type*} [Field K] (S : CauchyScheme) {g : FrameGeometry}
    (hg : FrameGeometry.ofParams S.geometry = some g) (x : K) (n : ℕ) :
    S.compile.cauchyFrameAt K x n =
      some (frameOfCell (RatData.ofTerms S.terms) x (g.cell n).1 (g.cell n).2 g.I) := by
  simp [PointForm.cauchyFrameAt, CauchyScheme.compile_cauchyTerms, CauchyScheme.compile_cauchyGeometry, hg]

/-- On a defined design no active pole meets a node `t ≥ 0`. -/
theorem CauchyScheme.Defined.node_ne {S : CauchyScheme} (h : S.Defined) {t : ℚ × ℕ × ℚ}
    (ht : t ∈ S.terms) (hact : S.netCoeff t.1 t.2.1 ≠ 0) (k : ℕ) : (k : ℚ) + t.1 ≠ 0 := by
  intro hk
  have hs : t.1 = -(k : ℚ) := by linarith
  exact h.2 t ht hact ⟨by rw [hs]; simp, by rw [hs]; simp⟩

end CatalanCore.Uniform.Content.Generic.HOL
