module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.JoinedHalfBounds

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Polynomial Set MeasureTheory
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem joined_half_integral_bound {n : ℕ} {bases : Powers} {width scale : ℕ} {p q : Jet}
    {f g : (Fin n → ℝ) → ℂ → ℂ}
    (hp : p.Realizes n bases width scale f) (hq : q.Realizes n bases width scale g)
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d)
    (hs : 0<scale) (hpc : p.fineCheck width=true) (hqc : q.fineCheck width=true)
    (η : Fin n → ℝ) (hη : ∀ i, |η i|≤1) (gl gr : ℝ → ℂ)
    (hgl : ContinuousOn gl (Icc 0 1)) (hgr : ContinuousOn gr (Icc 0 1))
    (hfl : ∀ s∈Icc (0:ℝ) 1, ∀ z : ℂ, ‖z‖=1 → (s:ℂ)=1/2+(z+z⁻¹)/4 → f η z=gl s)
    (hfr : ∀ s∈Icc (0:ℝ) 1, ∀ z : ℂ, ‖z‖=1 → (s:ℂ)=1/2+(z+z⁻¹)/4 → g η z=gr s) :
    (∫ s in (0:ℝ)..(1/2:ℝ), (gl s).re)+(∫ s in (1/2:ℝ)..1, (gr s).re) ≤
      (joinedHalfUpper bases width scale p q : ℝ)/(scale:ℝ) := by
  classical
  obtain ⟨P₀,P,hP₀,hP,hremP⟩ := jet_curve_remainder hp η hη gl hfl
  obtain ⟨Q₀,Q,hQ₀,hQ,hremQ⟩ := jet_curve_remainder hq η hη gr hfr
  let C := representedCurve bases p.centre P₀
  let D := representedCurve bases q.centre Q₀
  let V : Fin n → ℝ → ℂ := fun i => representedCurve bases (hp.firstPoly i) (P i)
  let W : Fin n → ℝ → ℂ := fun i => representedCurve bases (hq.firstPoly i) (Q i)
  have hleft := weighted_jet_error_bound false η C V gl p.bounds.remainder scale hgl
    (representedCurve_continuous _ _ _) (fun i => representedCurve_continuous _ _ _) hremP
  have hright := weighted_jet_error_bound true η D W gr q.bounds.remainder scale hgr
    (representedCurve_continuous _ _ _) (fun i => representedCurve_continuous _ _ _) hremQ
  simp only [halfStart,halfEnd,Bool.false_eq_true,ite_false,ite_true] at hleft hright
  have hpartsP : p.centre.stateCheck width=true ∧ p.first.all (Poly.stateCheck width)=true := by
    simpa only [Jet.fineCheck,Bool.and_eq_true] using hpc
  have hpartsQ : q.centre.stateCheck width=true ∧ q.first.all (Poly.stateCheck width)=true := by
    simpa only [Jet.fineCheck,Bool.and_eq_true] using hqc
  have hfirstP (i : Fin n) : (hp.firstPoly i).stateCheck width=true := by
    apply List.all_eq_true.mp hpartsP.2
    rw [hp.first_eq]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have hfirstQ (i : Fin n) : (hq.firstPoly i).stateCheck width=true := by
    apply List.all_eq_true.mp hpartsQ.2
    rw [hq.first_eq]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have hC := (weighted_represented_integral_bounds false hP₀ hpartsP.1 hs
    (Powers.value_pos bases _ ha hb hc hd)).2
  have hD := (weighted_represented_integral_bounds true hQ₀ hpartsQ.1 hs
    (Powers.value_pos bases _ ha hb hc hd)).2
  simp only [halfStart,halfEnd,Bool.false_eq_true,ite_false,ite_true] at hC hD
  have hVbound (i : Fin n) := joined_represented_integral_abs (hP i) (hQ i)
    (hfirstP i) (hfirstQ i) hs (Powers.value_pos bases _ ha hb hc hd)
      (Powers.value_pos bases _ ha hb hc hd)
  have hlin : (∑ i,η i*(∫ s in (0:ℝ)..(1/2:ℝ),(V i s).re))+
      (∑ i,η i*(∫ s in (1/2:ℝ)..1,(W i s).re)) ≤
      (((List.zipWith (joinedHalfAbsUpper bases width scale) p.first q.first).sum:ℕ):ℝ)/(scale:ℝ) := by
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ i,η i*((∫ s in (0:ℝ)..(1/2:ℝ),(V i s).re)+
          (∫ s in (1/2:ℝ)..1,(W i s).re)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ ≤ ∑ i,|(∫ s in (0:ℝ)..(1/2:ℝ),(V i s).re)+
          (∫ s in (1/2:ℝ)..1,(W i s).re)| := by
        apply Finset.sum_le_sum
        intro i hi
        exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hη i))
      _ ≤ ∑ i,(joinedHalfAbsUpper bases width scale (hp.firstPoly i) (hq.firstPoly i):ℝ)/(scale:ℝ) :=
        Finset.sum_le_sum (fun i _ => hVbound i)
      _ = _ := by
        rw [hp.first_eq,hq.first_eq,joined_zipWith_ofFn]
        simp [List.sum_ofFn,Nat.cast_sum,Finset.sum_div]
  have hR : (p.bounds.remainder:ℝ)/(scale:ℝ)/2+(q.bounds.remainder:ℝ)/(scale:ℝ)/2 ≤
      ((upperQuotient (p.bounds.remainder+q.bounds.remainder) 2:ℕ):ℝ)/(scale:ℝ) := by
    have hh := div_le_upperQuotient (p.bounds.remainder+q.bounds.remainder) 2 (by norm_num)
    have hh' := div_le_div_of_nonneg_right hh (Nat.cast_nonneg scale : (0:ℝ)≤ scale)
    push_cast at hh'
    convert hh' using 1 <;> ring
  simp only [joinedHalfUpper,Int.cast_add,Int.cast_natCast,add_div]
  change (∫ s in (0:ℝ)..(1/2:ℝ),(gl s).re)+(∫ s in (1/2:ℝ)..1,(gr s).re) ≤ _
  dsimp only [C,D] at hleft hright
  linarith

#print axioms joined_half_integral_bound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

