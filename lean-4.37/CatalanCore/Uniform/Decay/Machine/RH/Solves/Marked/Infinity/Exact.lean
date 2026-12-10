module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.TailGerm
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.RawExact

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

noncomputable def physicalFrame {P : Parameters} {C : Curve P} (A : DensityData C)
    (j : ℕ) (t k : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  rawFrame (physicalDiagonal C j ((offset P o).n : ℤ) z)
    (physicalTail A j t k o 0 z) (physicalTail A j t k o 1 z)

theorem inverse_small_on_exterior {P : Parameters} {C : Curve P} (A : DensityData C)
    {R : ℝ} (hR : 0 ≤ R) (hRS : 8 / A.S ≤ R) {z : ℂ} (hz : z ∈ exterior R) :
    ‖z⁻¹‖ ≤ A.S / 8 := by
  have hz0 := exterior_nonzero hR hz
  have hzN : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hbig : 8 / A.S < ‖z‖ := hRS.trans_lt hz
  rw [norm_inv, inv_le_iff_one_le_mul₀ hzN]
  have hp := (div_lt_iff₀ A.S_pos).mp hbig
  nlinarith

theorem physicalFrame_exact {P : Parameters} {C : Curve P} (A : DensityData C)
    {R : ℝ} (hR : 1 < R) (hL : -C.uL ≤ R) (hM : C.m₂ ≤ R) (hRS : 8 / A.S ≤ R)
    {j : ℕ} (hj : A.start ≤ j) (t k : ℂ) (o : Offset P) :
    SimpleEnd.ExactFrame (exterior R) (Beta.tuple P j o) t k (physicalFrame A j t k o) := by
  have hR0 : 0 ≤ R := (zero_lt_one.trans hR).le
  have hreg : (-1 : ℂ) ∉ exterior R ∧ (0 : ℂ) ∉ exterior R ∧ (1 : ℂ) ∉ exterior R := by
    refine ⟨?_, ?_, ?_⟩ <;> intro hn <;> change R < ‖(_ : ℂ)‖ at hn <;> norm_num at hn <;> linarith
  apply rawFrame_exact (J := exteriorJump (Beta.tuple P j o) t k) (exterior_open R) hreg (Beta.tuple P j o) t k
    (fun a z => physicalDiagonal C j ((offset P o).n : ℤ) z a)
    (physicalTail A j t k o 0) (physicalTail A j t k o 1)
  · intro z hz a
    exact physicalDiagonal_analytic C j _ hR0 hL hM hz a
  · intro z hz a
    exact physicalDiagonal_ne_zero C j _ (exterior_nonzero hR0 hz) a
  · exact (physicalTail_holo A hj t k o 0).mono (fun _ hz => hz.2)
  · exact (physicalTail_holo A hj t k o 1).mono (fun _ hz => hz.2)
  · intro x hx z
    have hxN : 1 < |x| := by
      have hnx : R < ‖(x : ℂ)‖ := hx
      rw [Complex.norm_real, Real.norm_eq_abs] at hnx
      linarith
    apply exterior_jump_eq _ t k _ z
    rcases lt_abs.mp hxN with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)
  · intro x hx
    have hx0 : x ≠ 0 := by
      intro he
      exact exterior_nonzero hR0 hx (by simpa only [he, Complex.ofReal_zero])
    have hxInv := inverse_small_on_exterior A hR0 hRS hx
    obtain ⟨S, hS, hrelS⟩ := physicalTail_germ A hj t k o 0 hx0 hxInv
    obtain ⟨Q, hQ, hrelQ⟩ := physicalTail_germ A hj t k o 1 hx0 hxInv
    refine ⟨S, Q, hS, hQ, ?_⟩
    filter_upwards [hrelS, hrelQ] with z hzS hzQ
    exact ⟨fun him => ⟨hzS.1 him, hzQ.1 him⟩, fun him => ⟨hzS.2 him, hzQ.2 him⟩⟩

#print axioms physicalFrame_exact

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
