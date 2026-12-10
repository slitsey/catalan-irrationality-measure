module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientBounded

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
open Complex Set Filter Topology

/-- A small rational check, suitable for a fixed root box's chosen amplitude. -/
def amplitudeCheck (a d b K : ℚ) : Bool := decide (0<a ∧ 0<d ∧ 0<K ∧ 0≤b ∧ b+1≤K*d*a)

 theorem amplitudeCheck_sound (a d b K : ℚ) (h : amplitudeCheck a d b K=true) :
    0<a ∧ 0<d ∧ 0<K ∧ 0≤b ∧ b+1≤K*d*a := by simpa [amplitudeCheck] using h

 theorem Regular.bounded_of_scale_bounds {L : Layout} {M : ℚ×ℚ} {x : Fin L.parameterCount→ℝ} {y : ℝ→ℂ}
    (h : Regular L M x y) (K a d b : ℚ) (hK : 0<K) (ha : 0<a) (hd : 0<d)
    (hR : ∀t∈Icc (0 : ℝ) 1,(a : ℝ)^2≤‖blockValue L .radicand x t‖)
    (hD : ∀t∈Icc (0 : ℝ) 1,(d : ℝ)≤‖blockValue L .denominator x t‖)
    (hB : ∀t∈Icc (0 : ℝ) 1,‖blockValue L .numerator x t‖≤(b : ℝ))
    (hAmp : b≤K*d*a) : (descriptor L M K).Bounded x y := by
  have hKr : 0<(K : ℝ) := by exact_mod_cast hK
  have har : 0<(a : ℝ) := by exact_mod_cast ha
  have hdr : 0<(d : ℝ) := by exact_mod_cast hd
  have hamp : (b : ℝ)≤(K : ℝ)*(d : ℝ)*(a : ℝ) := by exact_mod_cast hAmp
  have hnormK : ‖(K : ℂ)‖=(K : ℝ) := by
    have he : (K : ℂ)=((K : ℝ) : ℂ) := by norm_cast
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hKr]
  refine ⟨by norm_num [descriptor],?_⟩
  intro t ht
  have hti := Ioo_subset_Icc_self ht
  have hs := congrArg norm (h.square t hti)
  simp only [norm_mul,norm_pow] at hs
  have hy : (a : ℝ)≤‖normalizer M‖*‖y t‖ := by
    have hrl := hR t hti
    have hn : 0≤‖normalizer M‖*‖y t‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith
  have hdl := hD t hti
  have hbl := hB t hti
  have hp : (d : ℝ)*(a : ℝ)≤‖blockValue L .denominator x t‖*‖normalizer M‖*‖y t‖ := by
    calc
      (d : ℝ)*(a : ℝ)≤‖blockValue L .denominator x t‖*(‖normalizer M‖*‖y t‖) :=
        mul_le_mul hdl hy har.le (norm_nonneg _)
      _ = _ := by ring
  have hbound : (b : ℝ)≤(K : ℝ)*‖blockValue L .denominator x t‖*‖normalizer M‖*‖y t‖ := by
    calc
      (b : ℝ)≤(K : ℝ)*((d : ℝ)*(a : ℝ)) := by nlinarith [hamp]
      _ ≤ (K : ℝ)*(‖blockValue L .denominator x t‖*‖normalizer M‖*‖y t‖) := mul_le_mul_of_nonneg_left hp hKr.le
      _ = _ := by ring
  have hdp : 0<‖blockValue L .denominator x t‖ := lt_of_lt_of_le hdr hdl
  have hyp : 0<‖normalizer M‖*‖y t‖ := lt_of_lt_of_le har hy
  have hc : ((descriptor L M K).C : ℝ)*(t*(1-t))^(-((descriptor L M K).s : ℝ))=1 := by norm_num [descriptor]
  rw [hc,descriptor_integrand,norm_div,norm_mul,norm_mul,norm_mul,hnormK]
  apply (div_le_iff₀ (show 0<(K : ℝ)*‖blockValue L .denominator x t‖*‖normalizer M‖*‖y t‖ by nlinarith [mul_pos hKr (mul_pos hdp hyp)])).mpr
  simpa only [one_mul] using hbl.trans hbound

/-- Chosen K is certified by rational margins; the geometric factor theorems
supply the three displayed coefficient bounds from finite box inequalities. -/
theorem Regular.boundedNear_chosenScale {L : Layout} {M : ℚ×ℚ} {x : Fin L.parameterCount→ℝ} {y : ℝ→ℂ}
    (h : Regular L M x y) (K a d b : ℚ) (hc : amplitudeCheck a d b K=true)
    (hR : ∀t∈Icc (0 : ℝ) 1,4*(a : ℝ)^2≤‖blockValue L .radicand x t‖)
    (hD : ∀t∈Icc (0 : ℝ) 1,2*(d : ℝ)≤‖blockValue L .denominator x t‖)
    (hB : ∀t∈Icc (0 : ℝ) 1,‖blockValue L .numerator x t‖≤(b : ℝ)) :
    (descriptor L M K).BoundedNear x := by
  obtain ⟨ha,hd,hK,hb,hamp⟩ := amplitudeCheck_sound a d b K hc
  have har : 0<(a : ℝ) := by exact_mod_cast ha
  have hdr : 0<(d : ℝ) := by exact_mod_cast hd
  have hsq : 0<(a : ℝ)^2 := sq_pos_of_pos har
  filter_upwards [h.eventually_regular,uniform_block_changes L .radicand x ((a : ℝ)^2) hsq,
    uniform_block_changes L .denominator x (d : ℝ) hdr,uniform_block_changes L .numerator x 1 (by norm_num)] with u hu hRu hDu hBu
  refine ⟨perturbedBranch L x y u,hu.isBranch K (ne_of_gt hK),?_⟩
  apply hu.bounded_of_scale_bounds K a d (b+1) hK ha hd
  · intro t ht
    have hl := hR t ht
    have he := hRu t ht
    have hn := norm_sub_norm_le (blockValue L .radicand x t) (blockValue L .radicand u t)
    rw [norm_sub_rev] at hn
    nlinarith
  · intro t ht
    have hl := hD t ht
    have he := hDu t ht
    have hn := norm_sub_norm_le (blockValue L .denominator x t) (blockValue L .denominator u t)
    rw [norm_sub_rev] at hn
    linarith
  · intro t ht
    have hl := hB t ht
    have he := hBu t ht
    have hn := norm_add_le (blockValue L .numerator u t-blockValue L .numerator x t) (blockValue L .numerator x t)
    rw [sub_add_cancel] at hn
    push_cast
    linarith
  · exact hamp

#print axioms Regular.boundedNear_chosenScale
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
