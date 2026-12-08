module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.ComplexBoundaryTools
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.ComplexDeriv

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive
open Set Filter Topology

/-- The closed cover boundary includes every real point except the projection pole. -/
def closedUpperPunctured : Set ℂ := {v | 0≤v.im ∧ v≠0}

private theorem ratio_im_nonneg (ξ η x : ℝ) (hη : 0<η) {v : ℂ} (hv : 0≤v.im) :
    0≤(Trace.ratio ξ η x v).im := by
  have ha := (w_positive ξ η x hη).le
  unfold Trace.ratio
  rw [Complex.div_im]
  simp only [← Complex.ofReal_inv,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,add_zero]
  rw [← sub_div]
  have he : v.im*(v.re+(w ξ η x)⁻¹)-(v.re-w ξ η x)*v.im =
      v.im*(w ξ η x+(w ξ η x)⁻¹) := by ring
  rw [he]
  exact div_nonneg (mul_nonneg hv (add_nonneg ha (inv_nonneg.mpr ha))) (Complex.normSq_nonneg _)

private theorem charge_factor (ξ η x : ℝ) (hη : 0<η) {v : ℂ} (hv : v≠0) :
    CoverAux.projection ξ η v-(x : ℂ) =
      ((η : ℂ)/(2*v))*(v-(w ξ η x : ℂ))*(v+(w ξ η x : ℂ)⁻¹) := by
  have ha : (w ξ η x : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (w_positive ξ η x hη))
  rw [← Trace.projection_real_coordinate ξ η x hη]
  unfold CoverAux.projection
  push_cast
  field_simp [hv,ha]
  <;> ring

private noncomputable def chargeBoundary (ξ η x : ℝ) (v : ℂ) : ℂ :=
  (CoverAux.projection ξ η v-(x : ℂ))^2/2*Complex.log (Trace.ratio ξ η x v)

private theorem chargeBoundary_factor (ξ η x : ℝ) (hη : 0<η) {v : ℂ} (hv : v≠0) :
    chargeBoundary ξ η x v = ((η : ℂ)/(2*v))^2/2 *
      (((v-(w ξ η x : ℂ))*(v+(w ξ η x : ℂ)⁻¹))^2*Complex.log (Trace.ratio ξ η x v)) := by
  unfold chargeBoundary
  rw [charge_factor ξ η x hη hv]
  ring

private theorem chargeBoundary_continuousWithinAt (ξ η x : ℝ) (hη : 0<η) {v : ℂ}
    (hv : v∈closedUpperPunctured) : ContinuousWithinAt (chargeBoundary ξ η x) closedUpperPunctured v := by
  let a : ℂ := (w ξ η x : ℂ)
  have ha : 0<w ξ η x := w_positive ξ η x hη
  have hk : ContinuousAt (fun u : ℂ => ((η : ℂ)/(2*u))^2/2) v := by
    exact ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero (by norm_num) hv.2)).pow 2).div_const 2
  have hg : Tendsto (fun u : ℂ => u-a) (𝓝[closedUpperPunctured] v) (𝓝 (v-a)) :=
    (continuous_id.sub continuous_const).continuousWithinAt.tendsto
  have hh : Tendsto (fun u : ℂ => u+a⁻¹) (𝓝[closedUpperPunctured] v) (𝓝 (v+a⁻¹)) :=
    (continuous_id.add continuous_const).continuousWithinAt.tendsto
  have hsum : a+a⁻¹≠0 := by
    rw [← Complex.ofReal_inv,← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos ha (inv_pos.mpr ha)))
  by_cases hg0 : v-a=0
  · have hvA : v=a := sub_eq_zero.mp hg0
    have hh0 : v+a⁻¹≠0 := by simpa only [hvA] using hsum
    have hp := logarithmicProduct_tendsto_zero (by simpa only [hg0] using hg) hh hh0
    have ht := hk.continuousWithinAt.tendsto.mul hp
    simp only [mul_zero] at ht
    have hvalue : chargeBoundary ξ η x v=0 := by
      change (CoverAux.projection ξ η v-(x : ℂ))^2/2*Complex.log ((v-a)/(v+a⁻¹))=0
      rw [hg0,zero_div,Complex.log_zero,mul_zero]
    rw [ContinuousWithinAt,hvalue]
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (chargeBoundary_factor ξ η x hη hu.2).symm
  · by_cases hh0 : v+a⁻¹=0
    · have hp := logarithmicProduct_pole_tendsto_zero hg (by simpa only [hh0] using hh) hg0
      have ht := hk.continuousWithinAt.tendsto.mul hp
      simp only [mul_zero] at ht
      have hvalue : chargeBoundary ξ η x v=0 := by
        change (CoverAux.projection ξ η v-(x : ℂ))^2/2*Complex.log ((v-a)/(v+a⁻¹))=0
        rw [hh0,div_zero,Complex.log_zero,mul_zero]
      rw [ContinuousWithinAt,hvalue]
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (chargeBoundary_factor ξ η x hη hu.2).symm
    · have hr : ContinuousAt (Trace.ratio ξ η x) v := by
        exact (continuous_id.sub continuous_const).continuousAt.div
          (continuous_id.add continuous_const).continuousAt hh0
      have hl := (log_continuousWithinAt_upper (ratio_im_nonneg ξ η x hη hv.1)
        (div_ne_zero hg0 hh0)).comp hr.continuousWithinAt
        (fun u (hu : u∈closedUpperPunctured) => ratio_im_nonneg ξ η x hη hu.1)
      have hz : ContinuousAt (CoverAux.projection ξ η) v :=
        (projection_hasDerivAt ξ η hv.2).continuousAt
      exact ((hz.sub continuousAt_const).pow 2 |>.div_const 2).continuousWithinAt.mul hl

 theorem complexSecondTerm_continuousWithinAt (ξ η x : ℝ) (hη : 0<η) {v : ℂ}
    (hv : v∈closedUpperPunctured) :
    ContinuousWithinAt (complexSecondTerm ξ η x) closedUpperPunctured v := by
  have hs : ContinuousWithinAt (CoverAux.tipRoot η) closedUpperPunctured v := (tipRoot_hasDerivAt η hv.2).continuousAt.continuousWithinAt
  have hl : ContinuousWithinAt Complex.log closedUpperPunctured v := (log_continuousWithinAt_upper hv.1 hv.2).mono (fun u (hu : u∈closedUpperPunctured) => hu.1)
  change ContinuousWithinAt (fun u => chargeBoundary ξ η x u-(R ξ η x : ℂ)/2*
    (CoverAux.tipRoot η u+((ξ-x : ℝ) : ℂ)*Complex.log u)) closedUpperPunctured v
  exact (chargeBoundary_continuousWithinAt ξ η x hη hv).fun_sub
    ((hs.fun_add (hl.const_mul ((ξ-x : ℝ) : ℂ))).const_mul ((R ξ η x : ℂ)/2))

 theorem complexV_continuousOn (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0<η) :
    ContinuousOn (complexV ξ η charges) closedUpperPunctured := by
  intro v hv
  have hz : ContinuousWithinAt (CoverAux.projection ξ η) closedUpperPunctured v := (projection_hasDerivAt ξ η hv.2).continuousAt.continuousWithinAt
  have hs : ContinuousWithinAt (fun u => (charges.map fun q =>
      (q.2 : ℂ)*complexSecondTerm ξ η q.1 u).sum) closedUpperPunctured v := by
    induction charges with
    | nil => simpa using (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℂ => (0 : ℂ)) _ v)
    | cons q qs ih =>
      simpa only [List.map_cons,List.sum_cons] using
        ((complexSecondTerm_continuousWithinAt ξ η q.1 hη hv).const_mul (q.2 : ℂ)).fun_add ih
  exact ((((hz.pow 2).const_mul ((Real.pi : ℂ)*Complex.I/2)).add
    (hz.const_mul (Trace.constant ξ η charges))).add hs).sub continuousWithinAt_const

#print axioms complexV_continuousOn
end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive


