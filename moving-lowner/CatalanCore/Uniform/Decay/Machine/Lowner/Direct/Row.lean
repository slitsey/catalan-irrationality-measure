module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Values
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.RealExists
public import Mathlib.Analysis.Real.Pi.Bounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Solution
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.Rate
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box Lowner.Banded.Root SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign

/-- The finite list of direct numerical receipts, independent of any real
solution or integral. The producer's soundness theorem is used below. -/
def valuesCheck {n : ℕ} (checks : Fin n → Bool) : Bool := (List.finRange n).all checks

noncomputable def junctionIntegral {D : ClassDRationalDesign} (B : BoxFormat D)
    (x : Fin B.dimension → ℝ) : ℝ :=
  (finiteData (B.family.data x) (B.values.J.eval x) 1 1).value.re

/-- Output of the direct period IVT plus the algebraic Krawczyk family. -/
def ExactSolution {D : ClassDRationalDesign} (B : BoxFormat D)
    (lo hi : Fin B.dimension → ℚ) : Prop :=
  ∃ x,InBox lo hi x ∧ (∀ e ∈ B.geometry.characteristicRows,e.eval x=0) ∧ junctionIntegral B x=0

/-- Function-level contract of the direct integral checker and finite/infinity
factor enclosures. It speaks only about the actual K/(D R) integrals. -/
def ValuesSound {D : ClassDRationalDesign} (B : BoxFormat D)
    (lo hi : Fin B.dimension → ℚ) (values : Fin B.values.leaves.length → RatInterval)
    (checks : Fin B.values.leaves.length → Bool) : Prop :=
  ∀ j,checks j=true → ∀ x,InBox lo hi x →
    (∀ e ∈ B.geometry.characteristicRows,e.eval x=0) →
    (values j).Contains (leafIntegral (B.values.leaves.get j) (B.family.data x) x)

theorem values_of_checks {D : ClassDRationalDesign} (B : BoxFormat D)
    (lo hi : Fin B.dimension → ℚ) (values : Fin B.values.leaves.length → RatInterval)
    (checks : Fin B.values.leaves.length → Bool)
    (hsound : ValuesSound B lo hi values checks) (hc : valuesCheck checks=true)
    (ha : B.algebraCheck lo hi=true) (x : Fin B.dimension → ℝ) (hx : InBox lo hi x)
    (hr : ∀ e ∈ B.geometry.characteristicRows,e.eval x=0) :
    ∀ j,(values j).Contains (B.actualValue x j) := by
  intro j
  rw [actualValue_eq_integral B lo hi x hx hr ha j]
  exact hsound j (List.all_eq_true.mp hc j (List.mem_finRange j)) x hx hr

/-- Generic row assembly: the algebraic and finite value/trace/phase Booleans,
one exact direct-period solution and the direct checker's soundness produce
Numbers. There is no per-row argument and no coefficient or sheet interface. -/
theorem numbers_of_checks {D : ClassDRationalDesign} (B : BoxFormat D) (P : BoxProgram B)
    (lo hi : Fin B.dimension → ℚ) (rho loss : ℚ)
    (values : Fin B.values.leaves.length → RatInterval) (pi : RatInterval)
    (hp : pi.Contains Real.pi) (hc : P.check rho loss lo hi values pi=true)
    (checks : Fin B.values.leaves.length → Bool) (hv : valuesCheck checks=true)
    (hsound : ValuesSound B lo hi values checks) (solution : ExactSolution B lo hi) :
    ∃ N : Numbers D,N.rho ≤ (rho : ℝ) ∧ N.delta=(loss : ℝ) := by
  obtain ⟨x,hx,hr,hz⟩ := solution
  have ha := (B.baseCheck_components P.trace rho loss lo hi values pi
    (P.components rho loss lo hi values pi hc).1).1
  have hvalues := values_of_checks B lo hi values checks hsound hv ha x hx hr
  have hzero : B.junctionValue x=0 := (junctionValue_eq_integral B lo hi x hx hr ha).trans hz
  let N := numbers_of_solution B P lo hi x hx hr hzero rho loss values hvalues pi hp hc
  exact ⟨N,numbers_of_solution_rho B P lo hi x hx hr hzero rho loss values hvalues pi hp hc,rfl⟩

section Rate
variable {D : ClassDRationalDesign} (B : BoxFormat D) (P : BoxProgram B)
    (lo hi : Fin B.dimension → ℚ) (rho loss : ℚ)
    (values : Fin B.values.leaves.length → RatInterval) (pi : RatInterval)
    (hp : pi.Contains Real.pi) (hc : P.check rho loss lo hi values pi=true)

def EndpointFits (c : EndpointCode D B.values.leaves B.values.J) : Prop :=
  ∀ (x : Fin B.dimension → ℝ) (hx : InBox lo hi x)
    (hr : ∀ e ∈ B.geometry.characteristicRows,e.eval x=0) (hz : B.junctionValue x=0)
    (hv : ∀ j,(values j).Contains (B.actualValue x j)),
    c.Fits (numbers_of_solution B P lo hi x hx hr hz rho loss values hv pi hp hc) x

/-- The same generic constructor also exports the unchanged endpoint rate
certificate, so existing measure consumers need no new numerical premise. -/
theorem numbers_rate_of_checks
    (checks : Fin B.values.leaves.length → Bool) (hv : valuesCheck checks=true)
    (hsound : ValuesSound B lo hi values checks) (solution : ExactSolution B lo hi)
    (c : EndpointCode D B.values.leaves B.values.J) (rate : ℚ)
    (hfits : EndpointFits B P lo hi rho loss values pi hp hc c)
    (hrate : c.check rate loss lo hi values pi=true) :
    ∃ N : Numbers D,RateCheck N (rate : ℝ) (rho : ℝ) := by
  obtain ⟨x,hx,hr,hz⟩ := solution
  have ha := (B.baseCheck_components P.trace rho loss lo hi values pi
    (P.components rho loss lo hi values pi hc).1).1
  have hvalues := values_of_checks B lo hi values checks hsound hv ha x hx hr
  have hzero : B.junctionValue x=0 := (junctionValue_eq_integral B lo hi x hx hr ha).trans hz
  let N := numbers_of_solution B P lo hi x hx hr hzero rho loss values hvalues pi hp hc
  have he : ∀ j,(values j).Contains (actualValues B.values.leaves N.toNumbersAlgebra x j) := by
    intro j
    change (values j).Contains (actualValues B.values.leaves (B.algebra lo hi x hx hr ha) x j)
    rw [←B.actualValue_eq lo hi x hx hr ha j]
    exact hvalues j
  exact ⟨N,c.check_sound N x (hfits x hx hr hzero hvalues) rate rho loss
    (numbers_of_solution_rho B P lo hi x hx hr hzero rho loss values hvalues pi hp hc)
    rfl lo hi hx values he pi hp hrate⟩
end Rate

#print axioms values_of_checks
#print axioms numbers_of_checks
#print axioms numbers_rate_of_checks
/-- One shared rational pi enclosure for every row's value and rate checks. -/
def piInterval : RatInterval :=
  ⟨3141592653589793238/1000000000000000000,3141592653589793239/1000000000000000000⟩

theorem pi_contains : piInterval.Contains Real.pi := by
  constructor <;> norm_num [piInterval,RatInterval.Contains]
  · linarith [Real.pi_gt_d20]
  · linarith [Real.pi_lt_d20]

/-- Generic producer adapters. Each soundness fact is proved once, universally
in RowData, by the direct integral, period and structural endpoint modules.
A row supplies certificate data, never any of these proofs. -/
structure Checkers (PeriodCertificate IntegralCertificate : Type) where
  cacheCheck : RowData PeriodCertificate IntegralCertificate → Bool := fun _ => true
  valueCheck : (r : RowData PeriodCertificate IntegralCertificate) → Fin r.format.values.leaves.length → Bool
  valueSound : ∀ r,cacheCheck r=true → ValuesSound r.format r.lo r.hi r.intervals (valueCheck r)
  periodCheck : RowData PeriodCertificate IntegralCertificate → Bool
  periodSound : ∀ r,cacheCheck r=true → periodCheck r=true → ExactSolution r.format r.lo r.hi
  endpointCheck : RowData PeriodCertificate IntegralCertificate → Bool
  endpointSound : ∀ r,endpointCheck r=true →
    ∀ hc : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true,
    EndpointFits r.format r.program r.lo r.hi r.rho r.loss r.intervals piInterval pi_contains hc r.endpoint

namespace RowData
variable {P I : Type} (r : RowData P I) (kernel : Checkers P I)

/-- The sole row check: algebra/trace/phase/value guards, the direct integral
receipts, the exact-period certificate, endpoint layout, and endpoint rate. -/
def check : Bool :=
  r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval &&
    valuesCheck (kernel.valueCheck r) && kernel.periodCheck r && kernel.endpointCheck r &&
    r.endpoint.check r.rate r.loss r.lo r.hi r.intervals piInterval && kernel.cacheCheck r

theorem numbers_rate_of_check (hc : r.check kernel=true) :
    ∃ N : Numbers r.design,RateCheck N (r.rate : ℝ) (r.rho : ℝ) := by
  have hsplit :
      (r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval &&
        valuesCheck (kernel.valueCheck r) && kernel.periodCheck r && kernel.endpointCheck r &&
        r.endpoint.check r.rate r.loss r.lo r.hi r.intervals piInterval)=true ∧ kernel.cacheCheck r=true :=
    by simpa only [check,Bool.and_eq_true] using hc
  have hs : ((((r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true ∧
      valuesCheck (kernel.valueCheck r)=true) ∧ kernel.periodCheck r=true) ∧
      kernel.endpointCheck r=true) ∧
      r.endpoint.check r.rate r.loss r.lo r.hi r.intervals piInterval=true) := by
    simpa only [check,Bool.and_eq_true] using hsplit.1
  exact numbers_rate_of_checks r.format r.program r.lo r.hi r.rho r.loss r.intervals piInterval
    pi_contains hs.1.1.1.1 (kernel.valueCheck r) hs.1.1.1.2 (kernel.valueSound r hsplit.2)
    (kernel.periodSound r hsplit.2 hs.1.1.2) r.endpoint r.rate
    (kernel.endpointSound r hs.1.2 hs.1.1.1.1) hs.2

/-- One row theorem gives the solving curve and the requested decay/rho;
content applies its existing design theorem to obtain the stated mu. -/
theorem curve_of_check (hc : r.check kernel=true) :
    Nonempty (Rows.SolvingCurve r.design (r.rate : ℝ) (r.rho : ℝ)) := by
  obtain ⟨N,hN⟩ := r.numbers_rate_of_check kernel hc
  exact ⟨solvingCurve_of_charge N
    (charge_of_real N (selectPair N) (realData N (selectPair N))) r.rate r.rho hN⟩
end RowData

#print axioms RowData.numbers_rate_of_check
#print axioms RowData.curve_of_check
end CatalanCore.Uniform.Decay.Machine.Direct
