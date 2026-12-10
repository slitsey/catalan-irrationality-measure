module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientRegular

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
open Set Filter Topology

/-- Every fully regularized coefficient curve admits a fixed rational outside
amplitude and a whole open coefficient neighborhood with C=1 and s=0.
Geometric paths discharge Regular using their factored endpoint cancellations. -/
theorem Regular.exists_scale_boundedNear {L : Layout} {M : ℚ×ℚ}
    {x : Fin L.parameterCount→ℝ} {y : ℝ→ℂ} (h : Regular L M x y) :
    ∃K : ℚ,0<K ∧ (descriptor L M K).BoundedNear x := by
  obtain ⟨d,hd,hD⟩ := h.eventually_denominator_lower
  obtain ⟨c,hc,hY⟩ := h.eventually_branch_lower
  obtain ⟨b,hb,hB⟩ := eventually_numerator_upper L x
  have hM : 0<‖normalizer M‖ := norm_pos_iff.mpr h.normalizer_ne
  have hprod : 0<d*‖normalizer M‖*c := mul_pos (mul_pos hd hM) hc
  obtain ⟨n,hn⟩ := exists_nat_gt (b/(d*‖normalizer M‖*c))
  let K : ℚ := (n+1 : ℕ)
  have hK : 0<K := by dsimp [K]; exact_mod_cast Nat.succ_pos n
  have hKr : 0<(K : ℝ) := by exact_mod_cast hK
  have hkn : (n : ℝ)<(K : ℝ) := by dsimp [K]; exact_mod_cast Nat.lt_succ_self n
  have hAmp : b<(K : ℝ)*(d*‖normalizer M‖*c) :=
    ((div_lt_iff₀ hprod).mp hn).trans (mul_lt_mul_of_pos_right hkn hprod)
  have hnormK : ‖(K : ℂ)‖=(K : ℝ) := by
    have he : (K : ℂ)=((K : ℝ) : ℂ) := by norm_cast
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hKr]
  refine ⟨K,hK,?_⟩
  unfold CurveIntegral.BoundedNear
  filter_upwards [h.eventually_regular,hD,hY,hB] with u hu hDu hYu hBu
  refine ⟨perturbedBranch L x y u,hu.isBranch K (ne_of_gt hK),?_,?_⟩
  · norm_num [descriptor]
  · intro t ht
    have hti : t∈Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hDl := hDu t hti
    have hYl := hYu t hti
    have hBl := hBu t hti
    have hDp : 0<‖blockValue L .denominator u t‖ := lt_of_lt_of_le hd hDl
    have hYp : 0<‖perturbedBranch L x y u t‖ := lt_of_lt_of_le hc hYl
    have hbound : d*‖normalizer M‖*c≤‖blockValue L .denominator u t‖*‖normalizer M‖*
        ‖perturbedBranch L x y u t‖ := by gcongr
    have hden : b≤(K : ℝ)*‖blockValue L .denominator u t‖*‖normalizer M‖*
        ‖perturbedBranch L x y u t‖ := by
      calc
        b ≤ (K : ℝ)*(d*‖normalizer M‖*c) := hAmp.le
        _ ≤ (K : ℝ)*(‖blockValue L .denominator u t‖*‖normalizer M‖*
            ‖perturbedBranch L x y u t‖) := mul_le_mul_of_nonneg_left hbound hKr.le
        _ = _ := by ring
    have hp : ((descriptor L M K).C : ℝ)*(t*(1-t))^(-((descriptor L M K).s : ℝ))=1 := by
      norm_num [descriptor]
    rw [hp,descriptor_integrand,norm_div,norm_mul,norm_mul,norm_mul,hnormK]
    apply (div_le_iff₀ (by positivity : 0<(K : ℝ)*‖blockValue L .denominator u t‖*
      ‖normalizer M‖*‖perturbedBranch L x y u t‖)).mpr
    simpa only [one_mul] using hBl.trans hden

#print axioms Regular.exists_scale_boundedNear
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
