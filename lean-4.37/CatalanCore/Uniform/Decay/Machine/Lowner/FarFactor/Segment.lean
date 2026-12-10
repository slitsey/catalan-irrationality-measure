module

public import CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor.Measure

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- The unit segment beginning one unit into the terminal ray is a genuine
submeasure of the allowed contour's arc-length measure. -/
theorem terminal_segment_le {γ : ℝ → ℂ} (hγ : LocallyLipschitzOn (Ici 0) γ)
    {T : ℝ} (hT : 0<T) (b : ℂ)
    (htail : ∀ t≥T,γ t=b+((t-T:ℝ):ℂ)*Complex.I)
    (f : ℂ → ℝ) (hf : Continuous f) (hf0 : ∀ z,0≤f z) :
    ENNReal.ofReal (∫ t in Icc (0:ℝ) 1,f ((b+Complex.I)+(t:ℂ)*Complex.I))≤
      ∫⁻ s,ENNReal.ofReal (f s.1) ∂(reflectedContour γ).measure := by
  let S : ℝ := T+1
  have hS : 0<S := by dsimp [S];linarith
  have he (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : γ (t+S)=(b+Complex.I)+(t:ℂ)*Complex.I := by
    rw [htail (t+S) (by dsimp [S];linarith [ht.1])]
    dsimp [S]
    push_cast
    ring
  have heq : (∫ t in Icc (0:ℝ) 1,f ((b+Complex.I)+(t:ℂ)*Complex.I))=
      ∫ t in Icc S (S+1),f (γ t) := by
    calc
      _ = ∫ t in Icc (0:ℝ) 1,f (γ (t+S)) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro t ht
        change f ((b+Complex.I)+(t:ℂ)*Complex.I)=f (γ (t+S))
        rw [he t ht]
      _ = ∫ t in (0:ℝ)..1,f (γ (t+S)) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Icc_eq_integral_Ioc]
      _ = ∫ t in S..(S+1),f (γ t) := by
        simpa only [zero_add,add_comm (1:ℝ) S] using
          intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=1) (fun t=>f (γ t)) S
      _ = _ := by
        rw [intervalIntegral.integral_of_le (show S≤S+1 by linarith),integral_Icc_eq_integral_Ioc]
  have hc : ContinuousOn (fun t=>f (γ t)) (Icc S (S+1)) :=
    hf.comp_continuousOn (hγ.continuousOn.mono (fun t ht=>show 0≤t from hS.le.trans ht.1))
  rw [heq,ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc (ae_of_all _ (fun t=>hf0 _)),
    reflectedContour_lintegral hγ _ (by fun_prop)]
  apply le_trans ?_ (le_add_of_nonneg_right bot_le)
  calc
    _ = ∫⁻ t in Icc S (S+1),ENNReal.ofReal ‖deriv γ t‖*ENNReal.ofReal (f (γ t)) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      change ENNReal.ofReal (f (γ t))=ENNReal.ofReal ‖deriv γ t‖*ENNReal.ofReal (f (γ t))
      rw [vertical_tail_deriv b htail (show T<t by dsimp [S] at ht;linarith [ht.1]),Complex.norm_I,ENNReal.ofReal_one,one_mul]
    _ ≤ _ := lintegral_mono_set (fun t ht=>hS.trans_le ht.1)

#print axioms terminal_segment_le
end CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor

