module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.JetHalfIntegral
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.WeightedCurveIntegral

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Polynomial Set MeasureTheory
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct
theorem joined_zipWith_ofFn {α β γ : Type*} (op : α → β → γ) {n : ℕ}
    (a : Fin n → α) (b : Fin n → β) :
    List.zipWith op (List.ofFn a) (List.ofFn b)=List.ofFn (fun i => op (a i) (b i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ,List.zipWith_cons_cons]; rw [ih]

theorem weighted_jet_error_bound {n : ℕ} (right : Bool) (η : Fin n → ℝ)
    (C : ℝ → ℂ) (V : Fin n → ℝ → ℂ) (g : ℝ → ℂ) (R scale : ℕ)
    (hg : ContinuousOn g (Icc (0:ℝ) 1)) (hC : Continuous C) (hV : ∀ i, Continuous (V i))
    (hrem : ∀ s∈Icc (0:ℝ) 1, ‖g s-C s-affineLinear (fun i => V i s) η‖≤(R:ℝ)/(scale:ℝ)) :
    (∫ s in halfStart right..halfEnd right, (g s).re) ≤
      (∫ s in halfStart right..halfEnd right, (C s).re)+
        (∑ i, η i*(∫ s in halfStart right..halfEnd right, (V i s).re))+
          (R:ℝ)/(scale:ℝ)/2 := by
  classical
  let a := halfStart right
  let b := halfEnd right
  have hab : a≤b := by cases right <;> norm_num [a,b,halfStart,halfEnd]
  have hsub : Icc a b ⊆ Icc (0:ℝ) 1 := by
    cases right
    · intro s h
      change s∈Icc (0:ℝ) (1/2) at h
      exact ⟨h.1,h.2.trans (by norm_num)⟩
    · intro s h
      change s∈Icc (1/2:ℝ) 1 at h
      exact ⟨(by norm_num : (0:ℝ)≤1/2).trans h.1,h.2⟩
  let L : ℝ → ℝ := fun s => ∑ i, η i*(V i s).re
  let E : ℝ → ℝ := fun s => (g s).re-(C s).re-L s
  have hL : Continuous L := by
    apply continuous_finsetSum
    intro i hi
    exact continuous_const.mul (Complex.continuous_re.comp (hV i))
  have hgi : IntervalIntegrable (fun s => (g s).re) volume a b :=
    (Complex.continuous_re.comp_continuousOn (hg.mono hsub)).intervalIntegrable_of_Icc hab
  have hCi : IntervalIntegrable (fun s => (C s).re) volume a b :=
    (Complex.continuous_re.comp hC).intervalIntegrable _ _
  have hLi : IntervalIntegrable L volume a b := hL.intervalIntegrable a b
  have hE (s : ℝ) (hss : s∈Icc (0:ℝ) 1) : |E s|≤(R:ℝ)/(scale:ℝ) := by
    have hh := Complex.abs_re_le_norm (g s-C s-affineLinear (fun i => V i s) η)
    have hlin : (affineLinear (fun i => V i s) η).re=L s := by
      simp [affineLinear,L,Complex.mul_re]
    simp only [Complex.sub_re,hlin] at hh
    exact hh.trans (hrem s hss)
  have hr := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (f:=E)
    (fun s hss => by
      rw [uIoc_of_le hab] at hss
      simpa only [Real.norm_eq_abs] using hE s (hsub ⟨hss.1.le,hss.2⟩))
  have hlength : |b-a|=(1/2:ℝ) := by cases right <;> norm_num [a,b,halfStart,halfEnd]
  rw [Real.norm_eq_abs,hlength] at hr
  have hEi : (∫ s in a..b, E s)≤(R:ℝ)/(scale:ℝ)/2 := by
    have hh := (le_abs_self _).trans hr
    convert hh using 1 <;> ring
  have heq : (∫ s in a..b,E s)=(∫ s in a..b,(g s).re)-
      (∫ s in a..b,(C s).re)-(∫ s in a..b,L s) := by
    rw [intervalIntegral.integral_sub (f:=fun s => (g s).re-(C s).re) (g:=L) (hgi.sub hCi) hLi,
      intervalIntegral.integral_sub (f:=fun s => (g s).re) (g:=fun s => (C s).re) hgi hCi]
  have hInt : (∫ s in a..b,L s)=∑ i,η i*(∫ s in a..b,(V i s).re) := by
    dsimp only [L]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
    · intro i hi
      exact (continuous_const.mul (Complex.continuous_re.comp (hV i))).intervalIntegrable _ _
  rw [heq,hInt] at hEi
  change (∫ s in a..b,(g s).re)≤_
  linarith


#print axioms weighted_jet_error_bound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals





