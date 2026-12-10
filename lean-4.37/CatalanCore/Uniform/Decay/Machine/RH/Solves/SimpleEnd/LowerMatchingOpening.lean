module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.LowerMatchingCb
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.LowerMatchingNormalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
theorem outer_active_ratio_phase {P : Parameters} (C : Curve P) (k : Fin 6) (j : ℕ)
    {z : ℂ} (v : ℂ) :
    outer C j z (activeFirst k) (activeFirst k)*v*
      (outer C j z (activeSecond k) (activeSecond k))⁻¹ =
      Complex.exp (((P.n0*j : ℝ) : ℂ)*(phase C (activeFirst k) z-phase C (activeSecond k) z))*
        (if k = 1 then (gapPhase C j)⁻¹ else 1)*v := by
  have he : ∀ a b : Fin 4, Complex.exp (((P.n0*j : ℝ) : ℂ)*(phase C a z-phase C b z)) =
      Complex.exp (((P.n0*j : ℝ) : ℂ)*phase C a z)*(Complex.exp (((P.n0*j : ℝ) : ℂ)*phase C b z))⁻¹ := by
    intro a b
    rw [mul_sub,Complex.exp_sub,div_eq_mul_inv]
  rw [he]
  fin_cases k <;> simp [outer,activeFirst,activeSecond,
    Seams.freePhase_eq_gapPhase_inv,mul_comm,mul_left_comm,mul_assoc]

theorem EndDisc.lower_phase_exponential {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) (j : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (endpointCentre C k : ℂ) B.radius) (him : z.im < 0) :
    Complex.exp (((P.n0*j : ℝ) : ℂ)*(phase C (activeFirst k) z-phase C (activeSecond k) z)) =
      Complex.exp (2*AiryProof.phase ((airyScale j : ℂ)*E.f z))*
        Complex.exp (((P.n0*j : ℝ) : ℂ)*reflectedScalar E.A z) := by
  rw [← Complex.exp_add,B.lower_scaled_phase j hz him]
  congr 1
  ring

theorem lower_opening_character_ratio (k : Fin 6) {κ w d₀ d₁ : ℂ}
    (hk : k ≠ 1) (hκ : κ ≠ 0) (hw : w ≠ 0) :
    -( ![1,1,κ⁻¹,κ⁻¹,κ^2,1] k)/w =
      (if bandRight k then 1 else -1)*
        (lowerCoefficients κ w d₀ d₁ k).1/(lowerCoefficients κ w d₀ d₁ k).2 := by
  fin_cases k <;> norm_num at hk
  all_goals simp [bandRight,lowerCoefficients]
  all_goals field_simp
  all_goals ring


theorem EndDisc.lower_conjugated_opening_noncb {P : Parameters} (hP : Admissible P) {C : Curve P}
    {k : Fin 6} {E : EndpointPhases C k} (B : EndDisc E) (hk : k ≠ 1)
    (j : ℕ) {t : ℂ} (ht : t ≠ 0) (o : Offset P) {z : ℂ}
    (hz : z ∈ Metric.ball (endpointCentre C k : ℂ) B.radius) (him : z.im < 0) :
    outer C j z (activeFirst k) (activeFirst k)*(-(rawOpeningWeight P k j t o z)⁻¹)*
      (outer C j z (activeSecond k) (activeSecond k))⁻¹ =
      (if bandRight k then 1 else -1)*
        Complex.exp (2*AiryProof.phase ((airyScale j : ℂ)*E.f z))*
        (lowerCoefficients (gapPhase C j)
          (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k)
          (endpointD k P o 0 z) (endpointD k P o 1 z) k).1/
        (lowerCoefficients (gapPhase C j)
          (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k)
          (endpointD k P o 0 z) (endpointD k P o 1 z) k).2 := by
  let w := physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k
  let R := rawOpeningWeight P k j t o z
  let c := lowerOpeningCharacter C k j
  let a := Complex.exp (((P.n0*j : ℝ) : ℂ)*reflectedScalar E.A z)
  let q := Complex.exp (2*AiryProof.phase ((airyScale j : ℂ)*E.f z))
  have hw : w ≠ 0 := (B.scalars z hz).actual_weight o _ ht |>.2
  have hc : c ≠ 0 := by
    dsimp [c,lowerOpeningCharacter]
    fin_cases k <;> simp [gapPhase,Complex.exp_ne_zero]
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have he : a*w = c*R := B.lower_raw_cancellation hP hk j t o hz him
  have hR : R ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    exact mul_ne_zero ha hw he
  have hcancel : a*(-R⁻¹) = -c/w := by
    apply (eq_div_iff hw).mpr
    calc
      _ = -(a*w)*R⁻¹ := by ring
      _ = -c := by rw [he]; field_simp
  have hratio := lower_opening_character_ratio (κ := gapPhase C j) (d₀ := endpointD k P o 0 z)
    (d₁ := endpointD k P o 1 z) k hk (Complex.exp_ne_zero _) hw
  change -c/w = _ at hratio
  rw [outer_active_ratio_phase C k j,if_neg hk,mul_one,B.lower_phase_exponential j hz him]
  change (q*a)*(-R⁻¹) = _
  rw [mul_assoc]
  rw [hcancel,hratio]
  ring

theorem EndDisc.lower_conjugated_opening_cb {P : Parameters} (hP : Admissible P) {C : Curve P}
    {E : EndpointPhases C 1} (B : EndDisc E) (j : ℕ) (o : Offset P) {z : ℂ}
    (hz : z ∈ Metric.ball (C.cb : ℂ) B.radius) (him : z.im < 0)
    (hm : -1 < z.re) (hp : z.re < 1) (hroot : intervalSq 2 (star z) = Beta.sq (star z)) :
    outer C j z 1 1*Beta.z₂ z^(2*(Beta.tuple P j o).g)*(outer C j z 0 0)⁻¹ =
      Complex.exp (2*AiryProof.phase ((airyScale j : ℂ)*E.f z))*
        (lowerCoefficients (gapPhase C j) 1 (endpointD 1 P o 0 z) (endpointD 1 P o 1 z) 1).1/
        (lowerCoefficients (gapPhase C j) 1 (endpointD 1 P o 0 z) (endpointD 1 P o 1 z) 1).2 := by
  have he := B.lower_cb_raw_cancellation hP j o hz him hm hp hroot
  have hd : endpointD 1 P o 1 z ≠ 0 := (B.scalars z hz).offset_weight o 1 |>.2
  have hκ : gapPhase C j ≠ 0 := Complex.exp_ne_zero _
  change outer C j z (activeFirst 1) (activeFirst 1)*Beta.z₂ z^(2*(Beta.tuple P j o).g)*
    (outer C j z (activeSecond 1) (activeSecond 1))⁻¹ = _
  rw [outer_active_ratio_phase C 1 j, if_pos rfl, B.lower_phase_exponential j hz him]
  let q := Complex.exp (2*AiryProof.phase ((airyScale j : ℂ)*E.f z))
  let a := Complex.exp (((P.n0*j : ℝ) : ℂ)*reflectedScalar E.A z)
  let R := Beta.z₂ z^(2*(Beta.tuple P j o).g)
  change a*R*endpointD 1 P o 1 z = _ at he
  change (q*a)*(gapPhase C j)⁻¹*R = _
  calc
    _ = q*(a*R*endpointD 1 P o 1 z)*(gapPhase C j)⁻¹/endpointD 1 P o 1 z := by field_simp
    _ = q*(gapPhase C j*endpointD 1 P o 0 z)*(gapPhase C j)⁻¹/endpointD 1 P o 1 z := by rw [he]
    _ = _ := by
      simp only [lowerCoefficients, Matrix.cons_val_one, Matrix.cons_val_zero]
      dsimp only [q]
      field_simp

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd


