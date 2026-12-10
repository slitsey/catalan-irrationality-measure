module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.CandidateCheckDefs
public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic

theorem candidateCheck_sound (scale delta : ℤ) (centre slopes coords : List ℤ)
    (direction : ℤ) (denominator : ℕ)
    (h : candidateCheck scale delta centre slopes coords direction denominator = true)
    {i : ℕ} (hi : i < 3) :
    |(coords.getD (i+1) 0 : ℝ)/(scale : ℝ)-
      ((centre.getD (i+1) 0 : ℝ)/(scale : ℝ)+
        (slopes.getD i 0 : ℝ)/(scale : ℝ)*
          ((direction : ℝ)*(delta : ℝ)/(scale : ℝ)))| ≤ 1/(denominator : ℝ) := by
  simp only [candidateCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have hs : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast h.1.1
  have hd : (0 : ℝ) < (denominator : ℝ) := by exact_mod_cast h.1.2.1
  have hb := h.2 i (List.mem_range.mpr hi)
  let n : ℤ := coords.getD (i+1) 0*scale-centre.getD (i+1) 0*scale-
    direction*slopes.getD i 0*delta
  have hb' : n.natAbs*denominator ≤ (scale*scale).toNat := hb
  have hnn : (((scale*scale).toNat : ℕ) : ℝ) = (scale : ℝ)^2 := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (mul_self_nonneg scale)]
    push_cast
    ring
  have hnb : |(n : ℝ)| *(denominator : ℝ) ≤ (scale : ℝ)^2 := by
    have hh : (n.natAbs : ℝ)*(denominator : ℝ) ≤ (((scale*scale).toNat : ℕ) : ℝ) := by
      exact_mod_cast hb'
    rw [hnn] at hh
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hh
  have hfrac : |(n : ℝ)| /(scale : ℝ)^2 ≤ 1/(denominator : ℝ) :=
    (div_le_div_iff₀ (sq_pos_of_pos hs) hd).mpr (by simpa using hnb)
  have he : (coords.getD (i+1) 0 : ℝ)/(scale : ℝ)-
      ((centre.getD (i+1) 0 : ℝ)/(scale : ℝ)+
        (slopes.getD i 0 : ℝ)/(scale : ℝ)*
          ((direction : ℝ)*(delta : ℝ)/(scale : ℝ))) = (n : ℝ)/(scale : ℝ)^2 := by
    dsimp [n]
    push_cast
    field_simp [hs.ne'] <;> ring
  rw [he,abs_div,abs_of_pos (sq_pos_of_pos hs)]
  exact hfrac

#print axioms candidateCheck_sound
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
