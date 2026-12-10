module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityGuardCompile

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

noncomputable def formValue (f : Form) (x : ℝ) : ℝ := (f.u : ℝ) + (f.v : ℝ) * x

theorem formValue_add (a b : Form) (x : ℝ) :
    formValue (addForms a b) x = formValue a x + formValue b x := by
  simp [formValue, addForms]
  <;> ring

theorem formValue_scale (c : ℚ) (a : Form) (x : ℝ) :
    formValue (scaleForm c a) x = (c : ℝ) * formValue a x := by
  simp [formValue, scaleForm]
  <;> ring

def formComparison (a b : Form) : RootAtom := ⟨b.v - a.v, b.u - a.u, false⟩

theorem formComparison_holds (a b : Form) (x : ℝ) :
    (formComparison a b).holds x ↔ formValue a x ≤ formValue b x := by
  simp [formComparison, RootAtom.holds, formValue]
  <;> constructor <;> intro h <;> nlinarith

theorem active_binary_guard {α : Type} (x : ℝ) (g : RootAtom) (a b : α) :
    Piece.active x [⟨[g], a⟩, ⟨[negateAtom g], b⟩] =
      (by classical exact [if g.holds x then a else b]) := by
  classical
  by_cases hg : g.holds x <;> simp [Piece.active, rootGuard, negateAtom_holds, hg]

theorem extremumPieces_active (isMin : Bool) (as bs : List (Piece Form))
    (a b : Form) (x : ℝ) (ha : Piece.active x as = [a]) (hb : Piece.active x bs = [b]) :
    ∃ f : Form, Piece.active x (extremumPieces isMin as bs) = [f] ∧
      formValue f x = if isMin then Min.min (formValue a x) (formValue b x)
        else Max.max (formValue a x) (formValue b x) := by
  classical
  let delta := if isMin then formComparison a b else formComparison b a
  refine ⟨if delta.holds x then a else b, ?_, ?_⟩
  · simpa only [extremumPieces_bind, Piece.active_bind, ha, hb,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, delta, formComparison] using active_binary_guard x delta a b
  · cases isMin
    · by_cases hba : formValue b x ≤ formValue a x
      · simp [delta, formComparison_holds, hba, max_eq_left hba]
      · simp [delta, formComparison_holds, hba, max_eq_right (le_of_not_ge hba)]
    · by_cases hab : formValue a x ≤ formValue b x
      · simp [delta, formComparison_holds, hab, min_eq_left hab]
      · simp [delta, formComparison_holds, hab, min_eq_right (le_of_not_ge hab)]

/-- Repeated guarded addition preserves one active affine germ. -/
theorem foldPieces_active {α : Type} (xs : List α) (compile : α → List (Piece Form))
    (value : α → ℝ) (x : ℝ)
    (hxs : ∀ i ∈ xs, ∃ f, Piece.active x (compile i) = [f] ∧ formValue f x = value i) :
    ∀ (acc : List (Piece Form)) (initial : Form), Piece.active x acc = [initial] →
      ∃ f, Piece.active x (xs.foldl (fun ps i => Piece.pair addForms ps (compile i)) acc) = [f] ∧
        formValue f x = formValue initial x + (xs.map value).sum := by
  revert hxs
  induction xs with
  | nil =>
      intro _ acc initial hacc
      exact ⟨initial, hacc, by simp⟩
  | cons i xs ih =>
      intro hxs acc initial hacc
      obtain ⟨fi, hfi, hvi⟩ := hxs i (by simp)
      have hnext : Piece.active x (Piece.pair addForms acc (compile i)) = [addForms initial fi] := by
        simp [Piece.active_pair, hacc, hfi]
      obtain ⟨out, hout, hvout⟩ := ih (fun j hj => hxs j (by simp [hj]))
        (Piece.pair addForms acc (compile i)) (addForms initial fi) hnext
      refine ⟨out, hout, ?_⟩
      rw [hvout, formValue_add, hvi]
      simp only [List.map_cons, List.sum_cons]
      ring

theorem foldZeroPieces_active {α : Type} (xs : List α) (compile : α → List (Piece Form))
    (value : α → ℝ) (x : ℝ)
    (hxs : ∀ i ∈ xs, ∃ f, Piece.active x (compile i) = [f] ∧ formValue f x = value i) :
    ∃ f, Piece.active x (xs.foldl (fun ps i => Piece.pair addForms ps (compile i)) zeroPieces) = [f] ∧
      formValue f x = (xs.map value).sum := by
  obtain ⟨f, hf, hv⟩ := foldPieces_active xs compile value x hxs zeroPieces ⟨0, 0⟩
    (by simp [zeroPieces, Piece.active, rootGuard])
  exact ⟨f, hf, by simpa [formValue] using hv⟩

theorem residue_formValue (a : ReciprocalAffine) (env : List ℤ) (k : ℤ) (x : ℝ) (hx : 0 < x) :
    formValue ⟨a.slope.eval env, a.intercept.eval env - k⟩ x =
      x * (a.cont env x - k) := by
  have hxne : x ≠ 0 := hx.ne'
  simp [formValue, ReciprocalAffine.cont, ReciprocalAffine.toAffine, Affine.cont]
  field_simp
  <;> ring

#print axioms extremumPieces_active
#print axioms foldZeroPieces_active

end CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
