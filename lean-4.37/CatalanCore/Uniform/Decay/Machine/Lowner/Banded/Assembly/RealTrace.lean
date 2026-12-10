module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.Primitive
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.BoundaryOdd
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Trace
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open Set Filter Topology Complex
open LownerSheet CoverAux

 theorem boundary_deck_at_raw {ξ η : ℝ} (hη : 0<η) {W : ℂ → ℂ}
    (hodd : ∀ w ∈ upper,W (deck w) = -W w)
    (hboundary : ∀ x : ℝ,x≠0 → ContinuousWithinAt W upper (x:ℂ)) (x : ℝ) :
    W (deck (rawRealSheet ξ η x)) = -W (rawRealSheet ξ η x) := by
  have hr := rawRealSheet_positive (ξ := ξ) hη x
  have he : ((rawRealSheet ξ η x).re:ℂ)=rawRealSheet ξ η x := by
    apply Complex.ext <;> simp [hr.2]
  have hh := boundary_odd_of_limits hodd hboundary (ne_of_gt hr.1)
  calc
    _ = W (deck ((rawRealSheet ξ η x).re:ℂ)) := congrArg (fun z => W (deck z)) he.symm
    _ = -W ((rawRealSheet ξ η x).re:ℂ) := by
      simpa only [deck,←Complex.ofReal_inv,←Complex.ofReal_neg] using hh
    _ = _ := congrArg (fun z => -W z) he

/-- The physical bank switch produces the real U representative directly,
without using a logarithmic formula for the Cover primitive. -/
theorem physical_real_trace (leg : AnalyticLeg) (ξ J : ℝ) {η : ℝ} (hη : 0<η)
    (ha : leg.γ 0=(ξ:ℂ)+(η:ℂ)*I) (hJ : leg.γ 1=(J:ℂ))
    (hup : ∀ t ∈ Ico (0:ℝ) 1,0<(leg.γ (t:ℂ)).im)
    (W : ℂ → ℂ) (hodd : ∀ w ∈ upper,W (deck w) = -W w)
    (hboundary : ∀ x : ℝ,x≠0 → ContinuousWithinAt W upper (x:ℂ))
    (hzero : (W (rawRealSheet ξ η J)).re=0) (x : ℝ) :
    reflectedPotential leg ξ η J W (x:ℂ)=
      -2*(if x<J then -(W (rawRealSheet ξ η x)).re else (W (rawRealSheet ξ η x)).re) := by
  by_cases hlt : x<J
  · rw [if_pos hlt,reflectedPotential_eq_primitive leg ξ η J W (by simp)
      (real_not_mem_arc leg hJ hup hlt.ne),physicalPrimitive,
      sheet_real_left leg hη ha hJ hup hlt,boundary_deck_at_raw hη hodd hboundary]
    simp [Complex.mul_re]
  · by_cases heq : x=J
    · subst x
      have hm : (J:ℂ) ∈ leg.range := ⟨1,by norm_num,by simpa using hJ⟩
      rw [reflectedPotential_eq_upper leg ξ η J W (by simp)]
      simp only [upperPotential,if_pos hm,lt_self_iff_false,ite_false,hzero,mul_zero]
    · have hgt : J<x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      rw [if_neg hlt,reflectedPotential_eq_primitive leg ξ η J W (by simp)
        (real_not_mem_arc leg hJ hup heq),physicalPrimitive,sheet_real_right leg hη ha hJ hup hgt]
      simp [Complex.mul_re]
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.physical_real_trace

