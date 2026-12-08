module

public import CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor.Growth

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor
open Filter Set MeasureTheory
open scoped BigOperators

/-- A fixed affine majorant for the logarithmic tail term. -/
theorem log_affine_bound (D c : ℝ) (hD : 0≤D) (hc : 0<c) :
    ∃ F : ℝ,0≤F ∧ ∀ r : ℝ,0≤r → D*Real.log (1+r)≤c/4*r+F := by
  let Q : ℝ := 1+4*D/c
  have hQ : 1≤Q := by dsimp [Q];have := div_nonneg (show (0:ℝ)≤4*D by positivity) hc.le;linarith
  have hQpos : 0<Q := by linarith
  have hDQ : D/Q≤c/4 := by
    apply (div_le_iff₀ hQpos).mpr
    dsimp [Q]
    field_simp
    nlinarith
  refine ⟨D*(1/Q+Real.log Q),by have := Real.log_nonneg hQ;positivity,?_⟩
  intro r hr
  have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<(1+r)/Q by positivity)
  rw [Real.log_div (by positivity) hQpos.ne'] at hh
  have hm := mul_le_mul_of_nonneg_left hh hD
  have hm' := mul_le_mul_of_nonneg_right hDQ hr
  have he : D*((1+r)/Q-1)=D/Q*r+D*(1/Q)-D := by ring
  rw [he] at hm
  nlinarith

/-- A linearly growing cutoff absorbs every scale-times-log tail error, with
an integrable exp(-r) majorant left over. -/
theorem tail_exponent_eventually (C D E c : ℝ) (hC : 0≤C) (hD : 0≤D)
    (hE : 0≤E) (hc : 0<c) :
    ∃ A : ℝ,1≤A ∧ ∀ᶠ n : ℕ in atTop,∀ r : ℝ,A*(n:ℝ)≤r →
      C*(n:ℝ)^2+D*n*Real.log (1+r)+E*n-c*n*r≤-r := by
  obtain ⟨F,hF,hlog⟩ := log_affine_bound D c hD hc
  let A : ℝ := 1+4*(C+E+F)/c
  have hA : 1≤A := by dsimp [A];have := div_nonneg (show (0:ℝ)≤4*(C+E+F) by positivity) hc.le;linarith
  have hcA : 4*(C+E+F)≤c*A := by dsimp [A];field_simp;nlinarith
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_ge_atTop (⌈2/c⌉₊+1)] with n hn r hr
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn2 : 2/c≤(n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2/c⌉₊≤n by omega))
  have hcn : 2≤c*n := by have := (div_le_iff₀ hc).mp hn2;nlinarith
  have hr0 : 0≤r := by have := mul_le_mul_of_nonneg_right hA (show (0:ℝ)≤n by positivity);nlinarith
  have hlog' := mul_le_mul_of_nonneg_right (hlog r hr0) (show (0:ℝ)≤n by positivity)
  have hcut := mul_le_mul_of_nonneg_left hr (show (0:ℝ)≤c*n by positivity)
  have hcost := mul_le_mul_of_nonneg_right hcA (sq_nonneg (n:ℝ))
  have hlin : 0≤(E+F)*n*(n-1) := by positivity
  have hdec := mul_le_mul_of_nonneg_right hcn hr0
  nlinarith

/-- The polynomial interpolation loss and the external polynomial factor are
uniformly dominated beyond a cutoff proportional to n. -/
theorem far_segment_factor_eventually (K p : ℕ) (b : ℂ) (c a d M : ℝ)
    (hc : 0<c) (ha : 0≤a) :
    ∃ A : ℝ,1≤A ∧ ∀ᶠ n : ℕ in atTop,∀ m≤K*n,∀ z : ℂ,
      A*(n:ℝ)≤‖z‖ → ∀ V : ℝ,c*‖z‖-a*Real.log (1+‖z‖)-d≤V →
      (1+‖z‖)^p*segmentFactor m b z*Real.exp ((n:ℝ)*(M-V))≤Real.exp (-‖z‖) := by
  obtain ⟨C,hC,hgrowth⟩ := segmentFactor_growth K b
  obtain ⟨A,hA,htail⟩ := tail_exponent_eventually C (C+p+a) |M+d| c hC (by positivity) (abs_nonneg _) hc
  refine ⟨A,hA,?_⟩
  filter_upwards [htail,eventually_gt_atTop 0] with n hn hn0 m hm z hz V hV
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn0
  have hlog : 0≤Real.log (1+‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
  have hp : (1+‖z‖)^p=Real.exp ((p:ℝ)*Real.log (1+‖z‖)) := by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
  have hg := mul_le_mul_of_nonneg_left (hgrowth n hn0 m hm z) (show (0:ℝ)≤(1+‖z‖)^p by positivity)
  have hh := mul_le_mul_of_nonneg_right hg (Real.exp_pos ((n:ℝ)*(M-V))).le
  apply hh.trans
  rw [hp,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht := hn ‖z‖ hz
  have hv := mul_le_mul_of_nonneg_left hV (show (0:ℝ)≤n by positivity)
  have hscale : 0≤(p:ℝ)*(n-1)*Real.log (1+‖z‖) := by positivity
  have hconst := mul_le_mul_of_nonneg_right (le_abs_self (M+d)) (show (0:ℝ)≤n by positivity)
  nlinarith

/-- One far particle is controlled by a fixed weighted segment, uniformly in
all coefficients and all fixed other particles. -/
theorem far_polynomial_eventually (K p : ℕ) (b : ℂ) (c a d M : ℝ)
    (hc : 0<c) (ha : 0≤a) (V : ℂ → ℝ) (hVcont : Continuous V)
    (hM : ∀ t ∈ Icc (0:ℝ) 1,V (b+(t:ℂ)*Complex.I)≤M)
    (E : Set ℂ) (hV : ∀ z ∈ E,c*‖z‖-a*Real.log (1+‖z‖)-d≤V z) :
    ∃ A : ℝ,1≤A ∧ ∀ᶠ n : ℕ in atTop,∀ m≤K*n,∀ P : Polynomial ℂ,P.natDegree≤m →
      ∀ z ∈ E,A*(n:ℝ)≤‖z‖ →
      (1+‖z‖)^p*(‖P.eval z‖^2*Real.exp (-(n:ℝ)*V z))≤
        Real.exp (-‖z‖)*∫ t in Icc (0:ℝ) 1,
          ‖P.eval (b+(t:ℂ)*Complex.I)‖^2*Real.exp (-(n:ℝ)*V (b+(t:ℂ)*Complex.I)) := by
  obtain ⟨A,hA,h⟩ := far_segment_factor_eventually K p b c a d M hc ha
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with n hn m hm P hP z hzE hz
  have hh := weighted_endpoint_le P hP b z n V hVcont (le_refl (V z)) hM
  have hm' := mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤(1+‖z‖)^p by positivity)
  have hI : 0≤∫ t in Icc (0:ℝ) 1,
      ‖P.eval (b+(t:ℂ)*Complex.I)‖^2*Real.exp (-(n:ℝ)*V (b+(t:ℂ)*Complex.I)) := integral_nonneg (fun _=>by positivity)
  have hh' := mul_le_mul_of_nonneg_right (hn m hm z hz (V z) (hV z hzE)) hI
  apply le_trans ?_ hh'
  convert hm' using 1 <;> ring

#print axioms far_polynomial_eventually
end CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor


