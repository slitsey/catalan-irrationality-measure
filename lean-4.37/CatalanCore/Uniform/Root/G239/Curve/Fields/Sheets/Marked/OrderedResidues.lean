module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ExtremalPair
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

theorem antitone_three_value_vector (v : Fin 4 → ℝ) (hm : Antitone v)
    (a b : ℝ) (ha : a < 0) (hb : b < a)
    (hv : ∀ i, v i=0 ∨ v i=a ∨ v i=b)
    (h0 : ∃ i, v i=0) (hae : ∃ i, v i=a)
    (hbc : (Finset.univ.filter (fun i => v i=b)).card=2) :
    v=![0,a,b,b] := by
  have hmin : ∀ i, b ≤ v i := by intro i; rcases hv i with h|h|h <;> rw [h] <;> linarith
  have hpair := antitone_minimum_double_fiber v hm b hmin hbc
  have h2 : v 2=b := (hpair 2).mpr (Or.inl rfl)
  have h3 : v 3=b := (hpair 3).mpr (Or.inr rfl)
  have hv0 : v 0=0 := by
    apply le_antisymm
    · rcases hv 0 with h|h|h <;> rw [h] <;> linarith
    · obtain ⟨i,hi⟩ := h0
      have hh := hm (show (0 : Fin 4) ≤ i by omega)
      simpa only [hi] using hh
  have hv1 : v 1=a := by
    obtain ⟨i,hi⟩ := hae
    have hi0 : i ≠ 0 := by intro he; subst i; rw [hv0] at hi; linarith
    have hi2 : i ≠ 2 := by intro he; subst i; rw [h2] at hi; linarith
    have hi3 : i ≠ 3 := by intro he; subst i; rw [h3] at hi; linarith
    have hi1 : i=1 := by omega
    simpa only [hi1] using hi
  funext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact h2
  · exact h3

#print axioms antitone_three_value_vector
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
