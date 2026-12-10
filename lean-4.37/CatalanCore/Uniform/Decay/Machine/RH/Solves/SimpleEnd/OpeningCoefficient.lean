module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.CbCancellation
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.OpeningAlgebra
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Conjugation
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem outer_active_ratio_upper {P : Parameters} (C : Curve P) (k : Fin 6) (j : ℕ)
    {z : ℂ} (him : 0 ≤ z.im) (v : ℂ) :
    outer C j z (activeFirst k) (activeFirst k)*v*
      (outer C j z (activeSecond k) (activeSecond k))⁻¹ =
      Complex.exp (((P.n0*j : ℝ) : ℂ)*(C.g (activeFirst k) z-C.g (activeSecond k) z))*
        (if k = 1 then (gapPhase C j)⁻¹ else 1)*v := by
  have he : ∀ a b : Fin 4, Complex.exp (((P.n0*j : ℝ) : ℂ)*(C.g a z-C.g b z)) =
      Complex.exp (((P.n0*j : ℝ) : ℂ)*C.g a z)*(Complex.exp (((P.n0*j : ℝ) : ℂ)*C.g b z))⁻¹ := by
    intro a b
    rw [mul_sub,Complex.exp_sub,div_eq_mul_inv]
  rw [he]
  fin_cases k <;> simp [outer,phase,him,activeFirst,activeSecond,
    Seams.freePhase_eq_gapPhase_inv,mul_comm,mul_left_comm,mul_assoc]

theorem EndDisc.upper_phase_exponential {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) (j : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (endpointCentre C k : ℂ) B.radius) (him : 0 < z.im) :
    Complex.exp (((P.n0*j : ℝ) : ℂ)*(C.g (activeFirst k) z-C.g (activeSecond k) z)) =
      Complex.exp (2*AiryProof.phase ((airyScale j : ℂ)*E.f z))*
        Complex.exp (((P.n0*j : ℝ) : ℂ)*E.A z) := by
  rw [← Complex.exp_add,B.scaled_phase j hz him]
  congr 1
  ring

theorem opening_character_ratio (k : Fin 6) {κ w d₀ d₁ : ℂ}
    (hk : k ≠ 1) (hκ : κ ≠ 0) (hw : w ≠ 0) :
    -( ![1,1,κ,κ,κ⁻¹^2,1] k)/w =
      (if (if k = 1 then false else bandRight k) then 1 else -1)*
        (upperCoefficients κ w d₀ d₁ k).1/(upperCoefficients κ w d₀ d₁ k).2 := by
  fin_cases k <;> norm_num at hk
  all_goals simp [bandRight,upperCoefficients]
  all_goals field_simp
  all_goals ring


theorem EndDisc.conjugated_opening_noncb {P : Parameters} (hP : Admissible P) {C : Curve P}
    {k : Fin 6} {E : EndpointPhases C k} (B : EndDisc E) (hk : k ≠ 1)
    (j : ℕ) {t : ℂ} (ht : t ≠ 0) (o : Offset P) {z : ℂ}
    (hz : z ∈ Metric.ball (endpointCentre C k : ℂ) B.radius) (him : 0 < z.im) :
    outer C j z (activeFirst k) (activeFirst k)*(-(rawOpeningWeight P k j t o z)⁻¹)*
      (outer C j z (activeSecond k) (activeSecond k))⁻¹ =
      (if (if k = 1 then false else bandRight k) then 1 else -1)*
        Complex.exp (2*AiryProof.phase ((airyScale j : ℂ)*E.f z))*
        (upperCoefficients (gapPhase C j)
          (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k)
          (endpointD k P o 0 z) (endpointD k P o 1 z) k).1/
        (upperCoefficients (gapPhase C j)
          (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k)
          (endpointD k P o 0 z) (endpointD k P o 1 z) k).2 := by
  let w := physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k
  let R := rawOpeningWeight P k j t o z
  let c := openingCharacter C k j
  let a := Complex.exp (((P.n0*j : ℝ) : ℂ)*E.A z)
  let q := Complex.exp (2*AiryProof.phase ((airyScale j : ℂ)*E.f z))
  have hw : w ≠ 0 := (B.scalars z hz).actual_weight o _ ht |>.2
  have hc : c ≠ 0 := by
    dsimp [c,openingCharacter]
    fin_cases k <;> simp [gapPhase,Complex.exp_ne_zero]
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have he : a*w = c*R := B.raw_cancellation hP hk j t o hz him
  have hR : R ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    exact mul_ne_zero ha hw he
  have hcancel : a*(-R⁻¹) = -c/w := by
    apply (eq_div_iff hw).mpr
    calc
      _ = -(a*w)*R⁻¹ := by ring
      _ = -c := by rw [he]; field_simp
  have hratio := opening_character_ratio (κ := gapPhase C j) (d₀ := endpointD k P o 0 z)
    (d₁ := endpointD k P o 1 z) k hk (Complex.exp_ne_zero _) hw
  change -c/w = _ at hratio
  rw [outer_active_ratio_upper C k j him.le,if_neg hk,mul_one,B.upper_phase_exponential j hz him]
  change (q*a)*(-R⁻¹) = _
  rw [mul_assoc]
  rw [hcancel,hratio]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
