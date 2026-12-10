module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.InputPointMeaning
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.Direct

private theorem ordinary_pair_mass (p : ℤ × ℤ) :
    ‖KernelPoint.complexPair p‖ ≤ (pointPairMass p : ℝ) := by
  simpa [KernelPoint.complexPair, pointPairMass, Nat.cast_natAbs, Int.cast_abs] using
    Complex.norm_le_abs_re_add_abs_im (KernelPoint.complexPair p)

private theorem ordinary_pair_mul (p q : ℤ × ℤ) :
    KernelPoint.complexPair (Kernel.cmul p q) =
      KernelPoint.complexPair p * KernelPoint.complexPair q := by
  apply Complex.ext <;>
    simp [KernelPoint.complexPair, Kernel.cmul, Complex.mul_re, Complex.mul_im] <;> ring

private theorem ordinary_pair_add (p q : ℤ × ℤ) :
    KernelPoint.complexPair (Kernel.cadd p q) =
      KernelPoint.complexPair p + KernelPoint.complexPair q := by
  simp [KernelPoint.complexPair, Kernel.cadd]
  ring

private theorem ordinary_pair_sub (p q : ℤ × ℤ) :
    KernelPoint.complexPair (pointPairSub p q) =
      KernelPoint.complexPair p - KernelPoint.complexPair q := by
  simp [KernelPoint.complexPair, pointPairSub]
  ring

private theorem ordinary_pair_scale (k : ℤ) (p : ℤ × ℤ) :
    KernelPoint.complexPair (pointPairScale k p) = (k : ℂ) * KernelPoint.complexPair p := by
  simp [KernelPoint.complexPair, pointPairScale]
  ring

private theorem ordinary_pair_lower (S : ℕ) (p : ℤ × ℤ)
    (h : (S : ℤ)^2 ≤ p.1^2 + p.2^2) :
    (S : ℝ) ≤ ‖KernelPoint.complexPair p‖ := by
  have hh : (S : ℝ)^2 ≤ (p.1 : ℝ)^2 + (p.2 : ℝ)^2 := by exact_mod_cast h
  have he : ‖KernelPoint.complexPair p‖^2 = (p.1 : ℝ)^2 + (p.2 : ℝ)^2 := by
    simpa [Complex.normSq_apply, KernelPoint.complexPair, pow_two] using
      Complex.sq_norm (KernelPoint.complexPair p)
  nlinarith [norm_nonneg (KernelPoint.complexPair p), Nat.cast_nonneg (α := ℝ) S]

theorem ordinaryNodeLabel_sound (S eps A B den : ℕ) (W Y : ℤ × ℤ)
    (oldInput newInput : Kernel.Poly)
    (hcheck : ordinaryNodeLabelCheck S eps A B den W Y oldInput newInput = true) :
    let w := KernelPoint.complexPair W / (S : ℂ)
    let y := KernelPoint.complexPair Y / (S : ℂ)
    let old := KernelPoint.complexPair (inputPointInteger oldInput) / (2 * (S : ℂ))
    let new := KernelPoint.complexPair (inputPointInteger newInput) / (2 * (S : ℂ))
    1 ≤ ‖w‖ ∧ 1 ≤ ‖w - 1‖ ∧
      ‖old + new + 2*y - ((A : ℂ)/(den : ℂ)/(w-1) - (B : ℂ)/(den : ℂ)/w)‖ ≤
        1/(eps : ℝ) := by
  let wm : ℤ × ℤ := (W.1 - (S : ℤ), W.2)
  let total := Kernel.cadd (Kernel.cadd (inputPointInteger oldInput) (inputPointInteger newInput))
    (pointPairScale 4 Y)
  let Q := pointPairSub (pointPairScale (A : ℤ) W) (pointPairScale (B : ℤ) wm)
  let N := pointPairSub (pointPairScale (den : ℤ) (Kernel.cmul (Kernel.cmul W wm) total))
    (pointPairScale (2*(S : ℤ)^2) Q)
  have hc : 0 < S ∧ 0 < eps ∧ 0 < den ∧ (S : ℤ)^2 ≤ W.1^2+W.2^2 ∧
      (S : ℤ)^2 ≤ wm.1^2+wm.2^2 ∧ eps * pointPairMass N ≤ 2*den*S^3 := by
    simpa only [ordinaryNodeLabelCheck, decide_eq_true_eq, wm, total, Q, N] using hcheck
  obtain ⟨hS, heps, hden, hW, hwm, hmass⟩ := hc
  have hSr : 0 < (S : ℝ) := by exact_mod_cast hS
  have her : 0 < (eps : ℝ) := by exact_mod_cast heps
  have hdr : 0 < (den : ℝ) := by exact_mod_cast hden
  have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hdc : (den : ℂ) ≠ 0 := by exact_mod_cast hden.ne'
  have hWl := ordinary_pair_lower S W hW
  have hml := ordinary_pair_lower S wm hwm
  have hWc : KernelPoint.complexPair W ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hSr hWl)
  have hmc : KernelPoint.complexPair wm ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hSr hml)
  have hshift : KernelPoint.complexPair wm / (S : ℂ) =
      KernelPoint.complexPair W / (S : ℂ) - 1 := by
    dsimp [wm, KernelPoint.complexPair]
    push_cast
    field_simp
    <;> ring
  dsimp only
  have hw : 1 ≤ ‖KernelPoint.complexPair W / (S : ℂ)‖ := by
    rw [norm_div, Complex.norm_natCast]
    exact (le_div_iff₀ hSr).2 (by simpa using hWl)
  have hm : 1 ≤ ‖KernelPoint.complexPair W / (S : ℂ) - 1‖ := by
    rw [← hshift, norm_div, Complex.norm_natCast]
    exact (le_div_iff₀ hSr).2 (by simpa using hml)
  refine ⟨hw, hm, ?_⟩
  rw [← hshift]
  have hidentity :
      KernelPoint.complexPair (inputPointInteger oldInput) / (2*(S : ℂ)) +
        KernelPoint.complexPair (inputPointInteger newInput) / (2*(S : ℂ)) +
        2*(KernelPoint.complexPair Y / (S : ℂ)) -
        ((A : ℂ)/(den : ℂ)/(KernelPoint.complexPair wm/(S : ℂ)) -
          (B : ℂ)/(den : ℂ)/(KernelPoint.complexPair W/(S : ℂ))) =
      KernelPoint.complexPair N /
        (2*(den : ℂ)*(S : ℂ)*KernelPoint.complexPair W*KernelPoint.complexPair wm) := by
    dsimp only [N, Q, total]
    simp only [ordinary_pair_sub, ordinary_pair_scale, ordinary_pair_mul, ordinary_pair_add,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    field_simp [hSc, hdc, hWc, hmc]
    <;> ring
  rw [hidentity, norm_div]
  have hnr : (eps : ℝ)*(pointPairMass N : ℝ) ≤ 2*(den : ℝ)*(S : ℝ)^3 := by
    exact_mod_cast hmass
  have hdpos : 0 < 2*(den : ℝ)*(S : ℝ)*‖KernelPoint.complexPair W‖*‖KernelPoint.complexPair wm‖ :=
    by positivity
  have hprod : (S : ℝ)^2 ≤ ‖KernelPoint.complexPair W‖*‖KernelPoint.complexPair wm‖ := by
    simpa [pow_two] using mul_le_mul hWl hml (le_of_lt hSr) (norm_nonneg _)
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  apply (div_le_div_iff₀ hdpos her).2
  have hn := mul_le_mul_of_nonneg_left (ordinary_pair_mass N) (le_of_lt her)
  have hd := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2*(den : ℝ)*(S : ℝ) by positivity)
  nlinarith

#print axioms ordinaryNodeLabel_sound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
