module

public import CatalanCore.Uniform.Decay.Machine.Lowner.GasIntegrable.Bound
public import CatalanCore.Uniform.Decay.Machine.Gas.BallArc.Exponential

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.GasIntegrable
open Set Filter MeasureTheory
open scoped ENNReal Topology

 theorem path_moment {γ : ℝ → ℂ} (hγ : LocallyLipschitzOn (Ici 0) γ)
    {T : ℝ} (hT : 0<T) (b : ℂ) (htail : ∀ t≥T,γ t=b+((t-T:ℝ):ℂ)*Complex.I)
    (V : ℂ → ℝ) (hV : Continuous V) (m : ℕ) (c d : ℝ) (hc : 0<c)
    (hcoerce : ∀ t>(0:ℝ),c*‖γ t‖-d≤V (γ t)) :
    IntegrableOn (fun t=>‖deriv γ t‖*(Real.exp (-V (γ t))*(1+‖γ t‖)^m)) (Ioi (0:ℝ)) := by
  let f : ℂ → ℝ := fun z=>Real.exp (-V z)*(1+‖z‖)^m
  have hf : Continuous f := by dsimp [f];fun_prop
  have hf0 (z : ℂ) : 0≤f z := by dsimp [f];positivity
  have hcγ : LocallyLipschitzOn (uIcc 0 T) γ :=
    hγ.mono (by rw [uIcc_of_le hT.le];exact Icc_subset_Ici_self)
  have hh := locallyLipschitz_intervalIntegrable hcγ
    (Complex.continuous_ofReal.comp hf).continuousOn
  have hh' : IntegrableOn (fun t=>(f (γ t):ℂ)*deriv γ t) (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hh
  have hhead : IntegrableOn (fun t=>‖deriv γ t‖*f (γ t)) (Icc 0 T) := by
    change Integrable _ _
    convert hh'.norm using 1
    funext t
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf0 _)]
    ring
  let B : ℝ := ‖b‖+|T|
  let C : ℝ := Real.exp (d+c*(T-b.im))*(1+B)^m
  have hB : 0≤B := by dsimp [B];positivity
  have hC : 0≤C := by dsimp [C];positivity
  have hmajor : IntegrableOn (fun t:ℝ=>C*(Real.exp (-c*|t|)*(1+|t|)^m)) (Ioi T) := by
    have hi := (BallArcAux.integrable_exponential_weight hc (Nat.cast_nonneg (α:=ℝ) m)).const_mul C
    simpa only [Real.rpow_natCast] using hi.integrableOn
  have htailInt : IntegrableOn (fun t=>‖deriv γ t‖*f (γ t)) (Ioi T) := by
    apply hmajor.mono'
    · have htcont : ContinuousOn γ (Ioi T) := hγ.continuousOn.mono
        (fun t ht=>show 0≤t from hT.le.trans (show T<t from ht).le)
      exact (measurable_deriv γ).norm.aestronglyMeasurable.mul
        ((hf.comp_continuousOn htcont).aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0<t := hT.trans ht
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hf0 _)),
        FarFactor.vertical_tail_deriv b htail ht,Complex.norm_I,one_mul]
      have hnorm : ‖γ t‖≤B+|t| := by
        rw [htail t ht.le]
        have hh := norm_add_le b (((t-T:ℝ):ℂ)*Complex.I)
        simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] at hh
        have hsub := abs_sub_le t 0 T
        dsimp [B]
        simp only [sub_zero,zero_sub,abs_neg] at hsub
        linarith
      have hpoly : (1+‖γ t‖)^m≤(1+B)^m*(1+|t|)^m := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        nlinarith [mul_nonneg hB (abs_nonneg t)]
      have him : b.im+(t-T)≤‖γ t‖ := by
        have hh := Complex.im_le_norm (γ t)
        conv_lhs at hh => rw [htail t ht.le]
        simpa using hh
      have hex : Real.exp (-V (γ t))≤Real.exp (d+c*(T-b.im))*Real.exp (-c*|t|) := by
        rw [← Real.exp_add,abs_of_pos ht0]
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_left him hc.le
        linarith [hcoerce t ht0]
      have hm := mul_le_mul hex hpoly (by positivity) (by positivity)
      dsimp [f,C]
      convert hm using 1 <;> ring
  exact (hhead.union htailInt).mono_set (by
    intro t ht
    by_cases h : t≤T
    · exact Or.inl ⟨ht.le,h⟩
    · exact Or.inr (lt_of_not_ge h))

 theorem allowed_moment (D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign)
    (pt : ℕ → ℝ) (Γ : Contour) (hΓ : AllowedContour D pt Γ)
    (V : ℂ → ℝ) (hV : Continuous V) (m : ℕ) (c d : ℝ) (hc : 0<c)
    (hcoerce : ∀ s∈Γ.support,c*‖s.1‖-d≤V s.1) :
    Integrable (fun s:Site=>Real.exp (-V s.1)*(1+‖s.1‖)^m) Γ.measure := by
  obtain ⟨γ,hγ,hzero,hpos,hcone,⟨T,hT,b,hb,htail⟩,rfl⟩ := hΓ.2.2
  have hu := path_moment hγ hT b htail V hV m c d hc (by
    intro t ht
    exact hcoerce (γ t,0,0) ⟨{γ:=γ,J:=Ioi 0,bank:=0},by simp [reflectedContour],t,ht,rfl⟩)
  have hl := path_moment hγ hT b htail (fun z=>V (star z)) (hV.comp (by fun_prop)) m c d hc (by
    intro t ht
    have hh := hcoerce (star (γ t),0,0)
      ⟨{γ:=fun t=>star (γ t),J:=Ioi 0,bank:=0},by simp [reflectedContour],t,ht,rfl⟩
    simpa only [norm_star] using hh)
  have huf := (hasFiniteIntegral_iff_norm _).mp hu.hasFiniteIntegral
  have hlf := (hasFiniteIntegral_iff_norm _).mp hl.hasFiniteIntegral
  have hnu (t : ℝ) : 0≤‖deriv γ t‖*(Real.exp (-V (γ t))*(1+‖γ t‖)^m) := by positivity
  have hnl (t : ℝ) : 0≤‖deriv γ t‖*(Real.exp (-V (star (γ t)))*(1+‖γ t‖)^m) := by positivity
  simp only [Real.norm_of_nonneg (hnu _),ENNReal.ofReal_mul (norm_nonneg _)] at huf
  simp only [Real.norm_of_nonneg (hnl _),ENNReal.ofReal_mul (norm_nonneg _)] at hlf
  refine ⟨(by fun_prop),?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hf0 (s : Site) : 0≤Real.exp (-V s.1)*(1+‖s.1‖)^m := by positivity
  simp only [Real.norm_of_nonneg (hf0 _)]
  rw [reflectedContour_lintegral hγ _ (by fun_prop)]
  simp only [Complex.star_def,Complex.norm_conj] at *
  exact ENNReal.add_lt_top.mpr ⟨huf,hlf⟩

#print axioms allowed_moment
end CatalanCore.Uniform.Decay.Machine.Lowner.GasIntegrable



