module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HalfCurveBounds
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.JetCurve
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FixedBoundsSound

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Polynomial Set MeasureTheory
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

def jetHalfUpper (bases : Powers) (width scale : ℕ) (p : Jet) : ℤ :=
  halfUpper bases width scale p.centre+
    ((p.first.map (halfAbsUpper bases width scale)).sum:ℕ)+
    (upperQuotient p.bounds.remainder 2:ℕ)

 theorem jet_half_integral_bound {n : ℕ} {bases : Powers} {width scale : ℕ} {p : Jet}
    {f : (Fin n → ℝ) → ℂ → ℂ} (hp : p.Realizes n bases width scale f)
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d)
    (hs : 0<scale) (hcheck : p.fineCheck width=true)
    (η : Fin n → ℝ) (hη : ∀ i, |η i|≤1) (g : ℝ → ℂ)
    (hg : ContinuousOn g (Icc (0:ℝ) 1))
    (hcoord : ∀ s∈Icc (0:ℝ) 1, ∀ z : ℂ, ‖z‖=1 →
      (s:ℂ)=1/2+(z+z⁻¹)/4 → f η z=g s) :
    (∫ s in (0:ℝ)..(1/2:ℝ), (g s).re) ≤
      (jetHalfUpper bases width scale p:ℝ)/(scale:ℝ) := by
  classical
  obtain ⟨P₀,P,hP₀,hP,hrem⟩ := jet_curve_remainder hp η hη g hcoord
  let C : ℝ → ℂ := representedCurve bases p.centre P₀
  let V : Fin n → ℝ → ℂ := fun i => representedCurve bases (hp.firstPoly i) (P i)
  let L : ℝ → ℝ := fun s => ∑ i, η i*(V i s).re
  let E : ℝ → ℝ := fun s => (g s).re-(C s).re-L s
  have hC : Continuous C := representedCurve_continuous _ _ _
  have hV (i : Fin n) : Continuous (V i) := representedCurve_continuous _ _ _
  have hL : Continuous L := by
    apply continuous_finsetSum
    intro i hi
    exact continuous_const.mul (Complex.continuous_re.comp (hV i))
  have hsub : Icc (0:ℝ) (1/2:ℝ) ⊆ Icc (0:ℝ) 1 := by
    intro s hs
    exact ⟨hs.1,hs.2.trans (by norm_num)⟩
  have hgi : IntervalIntegrable (fun s => (g s).re) volume (0:ℝ) (1/2) :=
    (Complex.continuous_re.comp_continuousOn (hg.mono hsub)).intervalIntegrable_of_Icc (by norm_num)
  have hCi : IntervalIntegrable (fun s => (C s).re) volume (0:ℝ) (1/2) :=
    (Complex.continuous_re.comp hC).intervalIntegrable _ _
  have hLi : IntervalIntegrable L volume (0:ℝ) (1/2) := hL.intervalIntegrable _ _
  have hei : IntervalIntegrable E volume (0:ℝ) (1/2) := (hgi.sub hCi).sub hLi
  have hE (s : ℝ) (hss : s∈Icc (0:ℝ) 1) : |E s| ≤ (p.bounds.remainder:ℝ)/(scale:ℝ) := by
    have hr := hrem s hss
    have hlin : (affineLinear (fun i => V i s) η).re=L s := by
      simp [affineLinear,L,Complex.mul_re]
    have hh := Complex.abs_re_le_norm (g s-C s-affineLinear (fun i => V i s) η)
    simp only [Complex.sub_re,hlin] at hh
    exact hh.trans hr
  have hEi : (∫ s in (0:ℝ)..(1/2:ℝ), E s) ≤
      ((upperQuotient p.bounds.remainder 2:ℕ):ℝ)/(scale:ℝ) := by
    have hr := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=(1/2:ℝ)) (f:=E) (fun s hss => by
        rw [uIoc_of_le (by norm_num : (0:ℝ)≤1/2)] at hss
        simpa only [Real.norm_eq_abs] using hE s ⟨hss.1.le,hss.2.trans (by norm_num)⟩)
    norm_num at hr
    have hr' : (∫ s in (0:ℝ)..(1/2:ℝ), E s) ≤ (p.bounds.remainder:ℝ)/(scale:ℝ)/2 := by
      have hh := (le_abs_self _).trans hr
      convert hh using 1 <;> ring
    have hq := div_le_upperQuotient p.bounds.remainder 2 (by norm_num)
    calc
      _ ≤ (p.bounds.remainder:ℝ)/(scale:ℝ)/2 := hr'
      _ = ((p.bounds.remainder:ℝ)/2)/(scale:ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hq (Nat.cast_nonneg _)
  have hparts : p.centre.stateCheck width=true ∧ p.first.all (Poly.stateCheck width)=true := by
    simpa only [Jet.fineCheck,Bool.and_eq_true] using hcheck
  have hfirst (i : Fin n) : (hp.firstPoly i).stateCheck width=true := by
    apply List.all_eq_true.mp hparts.2
    rw [hp.first_eq]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have hCbound := (representedCurve_integral_bounds hP₀ hparts.1 hs
    (Powers.value_pos bases _ ha hb hc hd)).2
  have hVbound (i : Fin n) := representedCurve_integral_abs (hP i) (hfirst i) hs
    (Powers.value_pos bases _ ha hb hc hd)
  have hLbound : (∫ s in (0:ℝ)..(1/2:ℝ), L s) ≤
      ((p.first.map (halfAbsUpper bases width scale)).sum:ℕ)/(scale:ℝ) := by
    have hInt : (∫ s in (0:ℝ)..(1/2:ℝ), L s)=
        ∑ i, η i*(∫ s in (0:ℝ)..(1/2:ℝ), (V i s).re) := by
      dsimp only [L]
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul]
      · intro i hi
        exact (continuous_const.mul (Complex.continuous_re.comp (hV i))).intervalIntegrable _ _
    rw [hInt]
    calc
      _ ≤ ∑ i, |∫ s in (0:ℝ)..(1/2:ℝ), (V i s).re| := by
        apply Finset.sum_le_sum
        intro i hi
        exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hη i))
      _ ≤ ∑ i, (halfAbsUpper bases width scale (hp.firstPoly i):ℝ)/(scale:ℝ) :=
        Finset.sum_le_sum (fun i _ => hVbound i)
      _ = _ := by
        simp [hp.first_eq,List.map_ofFn,List.sum_ofFn,Function.comp_def,Nat.cast_sum,Finset.sum_div]
  have heq : (∫ s in (0:ℝ)..(1/2:ℝ), E s)=
      (∫ s in (0:ℝ)..(1/2:ℝ), (g s).re)-
        (∫ s in (0:ℝ)..(1/2:ℝ), (C s).re)-(∫ s in (0:ℝ)..(1/2:ℝ), L s) := by
    rw [intervalIntegral.integral_sub (f:=fun s => (g s).re-(C s).re) (g:=L) (hgi.sub hCi) hLi,
      intervalIntegral.integral_sub (f:=fun s => (g s).re) (g:=fun s => (C s).re) hgi hCi]
  rw [heq] at hEi
  simp only [jetHalfUpper,Int.cast_add,Int.cast_natCast,add_div]
  linarith

#print axioms jet_half_integral_bound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
