module

public import CatalanCore.Uniform.Decay.Machine.EP
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine
open Polynomial

private theorem gasLog_W_zero (p q : Polynomial ℂ) (hq : q ≠ 0) (hcop : IsCoprime p q)
    (hW : p.derivative * q - p * q.derivative = 0) :
    p.derivative = 0 ∧ q.derivative = 0 := by
  have he : p.derivative * q = p * q.derivative := sub_eq_zero.mp hW
  have hd : q ∣ q.derivative := hcop.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left q p.derivative)
  have hqd : q.derivative = 0 := Polynomial.dvd_derivative_iff.mp hd
  refine ⟨?_, hqd⟩
  rw [hqd, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_right hq

 theorem gasLog_regularFibers (p q : Polynomial ℂ) (hq : q ≠ 0) (hcop : IsCoprime p q) :
    ∃ E : Finset ℂ, ∀ a ∉ E,
      p - C a * q ≠ 0 ∧
      ∀ z, (p - C a * q).eval z = 0 →
        q.eval z ≠ 0 ∧ (p - C a * q).roots.count z = 1 := by
  classical
  let W := p.derivative * q - p * q.derivative
  have hcp (z : ℂ) : p.eval z ≠ 0 ∨ q.eval z ≠ 0 := by
    obtain ⟨u, v, huv⟩ := hcop
    have he := congrArg (Polynomial.eval z) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at he
    by_contra h
    push_neg at h
    rw [h.1, h.2, mul_zero, mul_zero, zero_add] at he
    exact zero_ne_one he
  by_cases hW : W = 0
  · obtain ⟨hpd, hqd⟩ := gasLog_W_zero p q hq hcop hW
    have hpC := Polynomial.eq_C_of_derivative_eq_zero hpd
    have hqC := Polynomial.eq_C_of_derivative_eq_zero hqd
    refine ⟨{p.coeff 0 / q.coeff 0}, ?_⟩
    intro a ha
    have hq0 : q.coeff 0 ≠ 0 := by intro h; apply hq; rw [hqC, h, Polynomial.C_0]
    have ha0 : p.coeff 0 - a * q.coeff 0 ≠ 0 := by
      intro he
      apply ha
      simp only [Finset.mem_singleton]
      exact (eq_div_iff hq0).mpr (sub_eq_zero.mp he).symm
    have hP : p - C a * q = C (p.coeff 0 - a * q.coeff 0) := by rw [hpC, hqC]; simp
    refine ⟨by rw [hP]; exact Polynomial.C_ne_zero.mpr ha0, ?_⟩
    intro z hz
    rw [hP, Polynomial.eval_C] at hz
    exact (ha0 hz).elim
  · refine ⟨W.roots.toFinset.image (fun z => p.eval z / q.eval z), ?_⟩
    intro a ha
    have hP : p - C a * q ≠ 0 := by
      intro he
      have hp : p = C a * q := sub_eq_zero.mp he
      apply hW
      dsimp [W]
      rw [hp, Polynomial.derivative_mul]
      simp only [Polynomial.derivative_C, zero_mul, zero_add]
      ring
    refine ⟨hP, ?_⟩
    intro z hz
    have hz' : p.eval z - a * q.eval z = 0 := by simpa using hz
    have hqz : q.eval z ≠ 0 := by
      intro h
      have hpz : p.eval z = 0 := by simpa [h] using hz'
      exact (hcp z).elim (fun h => h hpz) (fun h' => h' h)
    have hder : (p - C a * q).derivative.eval z ≠ 0 := by
      intro hd
      have hd' : p.derivative.eval z - a * q.derivative.eval z = 0 := by
        simpa [Polynomial.derivative_sub, Polynomial.derivative_mul] using hd
      have hwz : W.eval z = 0 := by
        dsimp [W]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul]
        linear_combination q.eval z * hd' - q.derivative.eval z * hz'
      apply ha
      apply Finset.mem_image.mpr
      refine ⟨z, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hW).mpr hwz), ?_⟩
      exact (div_eq_iff hqz).mpr (sub_eq_zero.mp hz')
    refine ⟨hqz, ?_⟩
    rw [Polynomial.count_roots]
    have hpos : 0 < (p - C a * q).rootMultiplicity z :=
      Polynomial.rootMultiplicity_pos'.mpr ⟨hP, hz⟩
    have hle : ¬ 1 < (p - C a * q).rootMultiplicity z := by
      intro h
      exact hder ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hP).mp h).2
    omega

end CatalanCore.Uniform.Decay.Machine
#print axioms CatalanCore.Uniform.Decay.Machine.gasLog_regularFibers
