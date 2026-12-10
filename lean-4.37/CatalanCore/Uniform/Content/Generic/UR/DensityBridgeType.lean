module

public import CatalanCore.Uniform.Content.Generic.UR.Readoff
public import CatalanCore.Uniform.Content.Generic.UR.DensityBridgeCount

@[expose] public section

/-!
# Density bridge (3): the type of a label, and the rung list as a function of the type

The datum shape of the class through `β` at modulus `x` is determined by the integers `q_T(x)` and the sides of
`β` against `φ_T(x)`, `ψ_T(x)` (`T` a threshold) and `c' x` (`SameCell` of `UR/Classes` is exactly this).  `tyOf`
records the sides; `datum_shape_eq_of_ty` is `datum_shape_eq` in these terms.  `readRungs_shape`: the rung list of
the first applicable row depends on the datum shape only (`UREntry.inv`), and `readRungs_URTable_indep` on no
`(n, p)`.  Hence, on a structural cell, `classRungs` is a function `Lst` of the type.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CatalanCore.Uniform.Content.Generic.UR

open Classical

/-- The sides of `β` against the breakpoint forms: `β ≤ φ_T`, `β < ψ_T` for each threshold, and `β < c' x`. -/
noncomputable def tyOf (G : NodeFamily) (x β : ℚ) : (G.thresholdSet → Bool × Bool) × Bool :=
  (fun T => (decide (β ≤ phi T.1 x), decide (β < psi T.1 x)), decide (β < G.cp * x))

lemma sameCell_of_ty (G : NodeFamily) {x₁ x₂ β₁ β₂ : ℚ} (hq : ∀ T ∈ G.thresholdSet, qT T x₁ = qT T x₂)
    (hty : tyOf G x₁ β₁ = tyOf G x₂ β₂) : SameCell G x₁ β₁ x₂ β₂ := by
  refine ⟨fun T hT => ⟨hq T hT, ?_, ?_⟩, ?_⟩
  · have := congrArg (fun t => (t.1 ⟨T, hT⟩).1) hty
    simpa [tyOf] using this
  · have := congrArg (fun t => (t.1 ⟨T, hT⟩).2) hty
    simpa [tyOf] using this
  · have := congrArg (fun t => t.2) hty
    simpa [tyOf] using this

/-- `datum_shape_eq` for labels of equal type. -/
theorem datum_shape_eq_of_ty (G : NodeFamily) {n₁ n₂ : ℕ} {x₁ x₂ β₁ β₂ : ℚ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hg₁ : Gen G.reflection x₁ β₁) (hg₂ : Gen G.reflection x₂ β₂)
    (hq : ∀ T ∈ G.thresholdSet, qT T x₁ = qT T x₂) (hty : tyOf G x₁ β₁ = tyOf G x₂ β₂) :
    (G.datum n₁ x₁ β₁).shape = (G.datum n₂ x₂ β₂).shape :=
  G.datum_shape_eq hx₁ hx₂ hg₁ hg₂ (sameCell_of_ty G hq hty)

lemma chiScale_one (F : NodeFamily) : F.chiScale 1 = F := by
  have h : F.character.map (fun c => { c with value := fun i => (1 : ℚ) * c.value i }) = F.character := by
    cases F.character with
    | none => rfl
    | some c => simp
  unfold NodeFamily.chiScale
  rw [h]

section Rows

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- The first applicable row depends on the datum shape only. -/
theorem readRungs_shape (T : List (UREntry v)) (k : ClassKind) (F : NodeFamily) (n p h : ℕ)
    {d d' : NodeDatum} (hs : d'.shape = d.shape) :
    readRungs T k F n p d' h = readRungs T k F n p d h := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    have h1 := e.inv k F 1 n p d d' hs
    rw [chiScale_one] at h1
    simp only [readRungs]
    by_cases hg : e.guard k F n p d
    · rw [if_pos hg, if_pos (h1.1.mpr hg), h1.2 h]
    · rw [if_neg hg, if_neg (fun h' => hg (h1.1.mp h')), ih]

/-- The rows of the table read neither `n` nor `p`. -/
theorem readRungs_URTable_indep (k : ClassKind) (F : NodeFamily) (n p n' p' h : ℕ) (d : NodeDatum) :
    readRungs (URTable v) k F n p d h = readRungs (URTable v) k F n' p' d h := by
  rfl

/-- Labels of the same type have the same read-off rung list (same `n`, `p`, `x`). -/
theorem classRungs_eq_of_shape (T : List (UREntry v)) (F : NodeFamily) (n p h : ℕ) {r r' : ℤ}
    (hk : classKind F r = classKind F r') (hs : (F.rdatum n p r').shape = (F.rdatum n p r).shape) :
    classRungs T F n p h r' = classRungs T F n p h r := by
  unfold classRungs
  rw [← hk]
  exact readRungs_shape T _ F n p h hs

end Rows

end CatalanCore.Uniform.Content.Generic.UR
