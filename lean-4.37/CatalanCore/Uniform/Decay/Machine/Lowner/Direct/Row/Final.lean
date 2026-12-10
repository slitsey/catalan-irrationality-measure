module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Structure
public import Mathlib.Data.Rat.Cast.Lemmas
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box Lowner.Banded.Root SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign

/-- Pure numerical target data. This representation makes existing content
theorems at decimal real bounds usable without any row-specific cast proof. -/
structure ScientificBounds where
  rateMantissa : ℕ
  rateNegativeExponent : Bool := true
  rateExponent : ℕ
  rhoMantissa : ℕ
  rhoNegativeExponent : Bool := true
  rhoExponent : ℕ

namespace ScientificBounds
def rateRat (s : ScientificBounds) : ℚ :=
  OfScientific.ofScientific s.rateMantissa s.rateNegativeExponent s.rateExponent
def rhoRat (s : ScientificBounds) : ℚ :=
  OfScientific.ofScientific s.rhoMantissa s.rhoNegativeExponent s.rhoExponent
noncomputable def rateReal (s : ScientificBounds) : ℝ :=
  OfScientific.ofScientific s.rateMantissa s.rateNegativeExponent s.rateExponent
noncomputable def rhoReal (s : ScientificBounds) : ℝ :=
  OfScientific.ofScientific s.rhoMantissa s.rhoNegativeExponent s.rhoExponent

theorem rate_cast (s : ScientificBounds) : (s.rateRat : ℝ)=s.rateReal :=
  Rat.cast_ofScientific s.rateMantissa s.rateNegativeExponent s.rateExponent
theorem rho_cast (s : ScientificBounds) : (s.rhoRat : ℝ)=s.rhoReal :=
  Rat.cast_ofScientific s.rhoMantissa s.rhoNegativeExponent s.rhoExponent
end ScientificBounds

namespace RowData
variable {P I : Type} (r : RowData P I) (kernel : Checkers P I)

structure CheckReceipts : Prop where
  program : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true
  values : valuesCheck (kernel.valueCheck r)=true
  period : kernel.periodCheck r=true
  endpoint : kernel.endpointCheck r=true
  rate : r.endpoint.check r.rate r.loss r.lo r.hi r.intervals piInterval=true
  cache : kernel.cacheCheck r=true

theorem check_components (hc : r.check kernel=true) : r.CheckReceipts kernel := by
  have hs : (((((r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true ∧
      valuesCheck (kernel.valueCheck r)=true) ∧ kernel.periodCheck r=true) ∧
      kernel.endpointCheck r=true) ∧
      r.endpoint.check r.rate r.loss r.lo r.hi r.intervals piInterval=true) ∧
      kernel.cacheCheck r=true) := by
    simpa only [check,Bool.and_eq_true] using hc
  exact ⟨hs.1.1.1.1.1,hs.1.1.1.1.2,hs.1.1.1.2,hs.1.1.2,hs.1.2,hs.2⟩

theorem finite_of_check (hc : r.check kernel=true) : r.FiniteReceipts piInterval :=
  r.combined_checked piInterval (r.check_components kernel hc).program

/-- The only content-side adapter. The common numerical theorem is applied
once; every existing row measure consumer is an instance of content. -/
theorem measure_of_check {Claim : Prop}
    (content : ∀ N : Numbers r.design,RateCheck N (r.rate : ℝ) (r.rho : ℝ) → Claim)
    (hc : r.check kernel=true) : Claim := by
  obtain ⟨N,hN⟩ := r.numbers_rate_of_check kernel hc
  exact content N hN

def withBounds (s : ScientificBounds) : RowData P I :=
  {r with rate := s.rateRat,rho := s.rhoRat}

/-- A row supplies only decimal target data, its existing content theorem,
and the single common check. No cast, node, box, sign or algebra proof is
generated in the row file. -/
theorem measure_of_scientific_check (s : ScientificBounds) {Claim : Prop}
    (content : ∀ N : Numbers r.design,RateCheck N s.rateReal s.rhoReal → Claim)
    (hc : (r.withBounds s).check kernel=true) : Claim := by
  apply (r.withBounds s).measure_of_check kernel (hc := hc)
  intro N hN
  have h : @RateCheck r.design N (s.rateRat : ℝ) (s.rhoRat : ℝ) := hN
  rw [s.rate_cast,s.rho_cast] at h
  exact content N h
-- GENERIC CONTENT DESIGN TRANSPORT
theorem measure_of_scientific_design_check (s : ScientificBounds)
    {D : ClassDRationalDesign} (hdesign : r.design=D) {Claim : Prop}
    (content : ∀ N : Numbers D,RateCheck N s.rateReal s.rhoReal → Claim)
    (hc : (r.withBounds s).check kernel=true) : Claim := by
  subst D
  exact r.measure_of_scientific_check kernel s content hc

/-- A single conditional-target adapter handles every content theorem whose
published constants are conditional. No case split is repeated in a row. -/
theorem measure_of_scientific_alternatives_check (condition : Prop) [Decidable condition]
    (left right : ScientificBounds) {D : ClassDRationalDesign} (hdesign : r.design=D)
    {Claim : Prop}
    (content : ∀ N : Numbers D,
      RateCheck N (if condition then left.rateReal else right.rateReal)
        (if condition then left.rhoReal else right.rhoReal) → Claim)
    (hc : (r.withBounds (if condition then left else right)).check kernel=true) : Claim := by
  subst D
  apply r.measure_of_scientific_check kernel (if condition then left else right) (hc := hc)
  intro N hN
  apply content N
  by_cases h : condition
  · simpa only [if_pos h] using hN
  · simpa only [if_neg h] using hN
end RowData

#print axioms ScientificBounds.rate_cast
#print axioms ScientificBounds.rho_cast
#print axioms RowData.check_components
#print axioms RowData.finite_of_check
#print axioms RowData.measure_of_check
#print axioms RowData.measure_of_scientific_check
theorem unit_ne_neg_one : (1 : ℚ)≠-1 := by norm_num

#print axioms RowData.measure_of_scientific_design_check
#print axioms RowData.measure_of_scientific_alternatives_check
end CatalanCore.Uniform.Decay.Machine.Direct
