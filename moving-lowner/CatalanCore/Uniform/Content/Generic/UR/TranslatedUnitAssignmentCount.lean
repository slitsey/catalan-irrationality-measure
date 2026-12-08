module
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCount
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCount
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL Finset

/-- The existing physical weighted-count estimate applies to any bounded
potentials. No eliminated-pivot edge feasibility is used in this lemma. -/
private theorem unitAssignment_count_side
    (D : TranslatedArmDesign) (hD : D.Covers) (M : TranslatedArmMode) (hM : M∈D.modes)
    (n p : ℕ) (deleted : List ℕ) (Q : ArmHigherPivotShape) (isRow : Bool) (B : ℕ)
    (hn : 0<n) (hp : p.Prime) (hpodd : p%2=1)
    (hdel : deleted.length≤D.depth) (hvalid : ∀ t∈deleted,t<n)
    (hphysical : ⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/((p:ℚ)/n)⌋₊+1≤B)
    (hpivot : Q.principalPeriods+Q.alternatingPeriods≤B) :
    let h := armHigherOrder D+1
    let xs := armHigherBorderedLabels D M n deleted p Q isRow
    let ts := if isRow then (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1
      else (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2
    let types := fun i : Fin xs.length => armHigherBorderedTypeIndex D M n deleted p Q isRow
      (xs.getD i.val (0,false))
    ∀ vs : List ℕ, (∀ a : Fin ts.length, vs.getD a.val 0≤h) →
      -(n:ℝ)*(∑ a : Fin ts.length, (armHigherTypeMass (ts.get a):ℝ)*(vs.getD a.val 0:ℝ))-
        (((armHigherResidualCountError D M+D.depth+54:ℕ):ℝ)*(ts.length:ℝ)*h+
          ((2*B*(D.depth+54):ℕ):ℝ)*h) ≤
        ∑ i : Fin xs.length, -(armHigherPivotCountPotential h vs types i:ℝ) := by
  classical
  intro h xs ts types vs hPot
  let weight : Fin ts.length→ℤ := fun a => -(vs.getD a.val 0:ℤ)
  let K := ((Finset.univ : Finset (Fin xs.length)).filter (fun i => types i=none)).card
  have hWeight (a : Fin ts.length) : |weight a|≤(h:ℤ) := by
    dsimp only [weight]
    rw [abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hPot a
  have hCount := armHigherPivot_retained_weighted_count D hD M hM n deleted p Q isRow
    xs.length rfl hn hp hpodd hdel hvalid weight h hWeight
  have hK := armHigherPivot_none_count D M (hD.2.2.2.2.2 M hM) n deleted p Q isRow
    xs.length rfl hn hp.pos hpodd hdel B hphysical hpivot
  have hOption : (∑ i : Fin xs.length, -(armHigherPivotCountPotential h vs types i:ℤ))=
      (∑ i : Fin xs.length, armHigherPivotCountWeight weight types i)-(K:ℤ)*h := by
    have hPoint : (∑ i : Fin xs.length, -(armHigherPivotCountPotential h vs types i:ℤ))=
        ∑ i : Fin xs.length, ((types i).map weight).getD (-(h:ℤ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      cases ht : types i <;> simp [armHigherPivotCountPotential,weight,ht]
    rw [hPoint,pivotCount_option_default]
    dsimp only [K,armHigherPivotCountWeight]
    ring
  have hOptionR : (∑ i : Fin xs.length, -(armHigherPivotCountPotential h vs types i:ℝ))=
      (∑ i : Fin xs.length, (armHigherPivotCountWeight weight types i:ℝ))-(K:ℝ)*h := by
    exact_mod_cast hOption
  have hMass : (∑ a : Fin ts.length, (armHigherTypeMass (ts.get a):ℝ)*(weight a:ℝ))=
      -(∑ a : Fin ts.length, (armHigherTypeMass (ts.get a):ℝ)*(vs.getD a.val 0:ℝ)) := by
    simp only [weight,Int.cast_neg,Int.cast_natCast,mul_neg,Finset.sum_neg_distrib]
  change |(∑ i : Fin xs.length, (armHigherPivotCountWeight weight types i:ℝ))-
    (n:ℝ)*(∑ a : Fin ts.length, (armHigherTypeMass (ts.get a):ℝ)*(weight a:ℝ))|≤_ at hCount
  rw [hMass] at hCount
  have hLower := (abs_le.mp hCount).1
  have hKR : (K:ℝ)≤((2*B*(D.depth+54):ℕ):ℝ) := by exact_mod_cast hK
  have hKh := mul_le_mul_of_nonneg_right hKR (Nat.cast_nonneg (α:=ℝ) h)
  rw [hOptionR]
  nlinarith only [hLower,hKh]

/-- Two physical-side count errors fit the existing explicit count debit.
The potentials are bounded only; no pivot-normalization term is added. -/
private theorem unitAssignment_count_both
    (D : TranslatedArmDesign) (hD : D.Covers) (M : TranslatedArmMode) (hM : M∈D.modes)
    (n p : ℕ) (deleted : List ℕ) (Q : ArmHigherPivotShape) (B : ℕ)
    (hn : 0<n) (hp : p.Prime) (hpodd : p%2=1)
    (hdel : deleted.length≤D.depth) (hvalid : ∀ t∈deleted,t<n)
    (hphysical : ⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/((p:ℚ)/n)⌋₊+1≤B)
    (hpivot : Q.principalPeriods+Q.alternatingPeriods≤B) :
    let h := armHigherOrder D+1
    let rows := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1
    let cols := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2
    let rx := armHigherBorderedLabels D M n deleted p Q true
    let cx := armHigherBorderedLabels D M n deleted p Q false
    let rt := fun i : Fin rx.length => armHigherBorderedTypeIndex D M n deleted p Q true
      (rx.getD i.val (0,false))
    let ct := fun i : Fin cx.length => armHigherBorderedTypeIndex D M n deleted p Q false
      (cx.getD i.val (0,false))
    ∀ ur uc : List ℕ, (∀ a : Fin rows.length,ur.getD a.val 0≤h) →
      (∀ a : Fin cols.length,uc.getD a.val 0≤h) →
      -(n:ℝ)*((∑ a : Fin rows.length,(armHigherTypeMass (rows.get a):ℝ)*(ur.getD a.val 0:ℝ))+
        (∑ a : Fin cols.length,(armHigherTypeMass (cols.get a):ℝ)*(uc.getD a.val 0:ℝ)))-
        (armHigherPivotCountDebit D M B:ℝ) ≤
        (∑ i : Fin rx.length,-(armHigherPivotCountPotential h ur rt i:ℝ))+
          (∑ i : Fin cx.length,-(armHigherPivotCountPotential h uc ct i:ℝ)) := by
  classical
  intro h rows cols rx cx rt ct ur uc hUr hUc
  let C : ℝ := ((armHigherResidualCountError D M+D.depth+54:ℕ):ℝ)
  let E : ℝ := ((D.depth+54:ℕ):ℝ)
  have hr := unitAssignment_count_side D hD M hM n p deleted Q true B hn hp hpodd hdel hvalid
    hphysical hpivot ur hUr
  have hc := unitAssignment_count_side D hD M hM n p deleted Q false B hn hp hpodd hdel hvalid
    hphysical hpivot uc hUc
  have hCastErr : ((2*B*(D.depth+54):ℕ):ℝ)=2*(B:ℝ)*E := by
    dsimp only [E]
    push_cast
    ring
  rw [hCastErr] at hr hc
  change -(n:ℝ)*(∑ a : Fin rows.length,(armHigherTypeMass (rows.get a):ℝ)*(ur.getD a.val 0:ℝ))-
    (C*(rows.length:ℝ)*h+2*(B:ℝ)*E*h)≤
      ∑ i : Fin rx.length,-(armHigherPivotCountPotential h ur rt i:ℝ) at hr
  change -(n:ℝ)*(∑ a : Fin cols.length,(armHigherTypeMass (cols.get a):ℝ)*(uc.getD a.val 0:ℝ))-
    (C*(cols.length:ℝ)*h+2*(B:ℝ)*E*h)≤
      ∑ i : Fin cx.length,-(armHigherPivotCountPotential h uc ct i:ℝ) at hc
  have hrange : armHigherPivotTypeRange D M ((p:ℚ)/n) Q≤B := max_le hphysical hpivot
  have hrl := armHigherPivotTypes_length_le D M (p%armConductor D) ((p:ℚ)/n) Q true
  have hcl := armHigherPivotTypes_length_le D M (p%armConductor D) ((p:ℚ)/n) Q false
  have hrlen : (rows.length:ℝ)≤20*(B:ℝ) := by
    exact_mod_cast hrl.trans (Nat.mul_le_mul_left 20 hrange)
  have hclen : (cols.length:ℝ)≤20*(B:ℝ) := by
    exact_mod_cast hcl.trans (Nat.mul_le_mul_left 20 hrange)
  have h0 : (0:ℝ)≤h := Nat.cast_nonneg _
  have hB0 : (0:ℝ)≤B := Nat.cast_nonneg _
  have hC0 : 0≤C := Nat.cast_nonneg _
  have hEC : E≤C := by
    dsimp only [E,C]
    push_cast
    have h := Nat.cast_nonneg (α:=ℝ) (armHigherResidualCountError D M)
    linarith
  have hCH : 0≤C*(h:ℝ) := mul_nonneg hC0 h0
  have her := mul_le_mul_of_nonneg_right hrlen hCH
  have hec := mul_le_mul_of_nonneg_right hclen hCH
  have hes := mul_le_mul_of_nonneg_left hEC
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) hB0) h0)
  have htotal : (C*(rows.length:ℝ)*h+2*(B:ℝ)*E*h)+
      (C*(cols.length:ℝ)*h+2*(B:ℝ)*E*h)≤44*(h:ℝ)*B*C := by
    nlinarith only [her,hec,hes]
  have hdebitEq : (armHigherPivotCountDebit D M B:ℝ)=100*(h:ℝ)*B*(C+1) := by
    simp only [armHigherPivotCountDebit,h,C,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    ring
  have hDebit : 44*(h:ℝ)*B*C≤(armHigherPivotCountDebit D M B:ℝ) := by
    rw [hdebitEq]
    have hHB := mul_nonneg h0 hB0
    have hHBC := mul_nonneg hHB hC0
    nlinarith only [hHB,hHBC]
  nlinarith only [hr,hc,htotal,hDebit]

#print axioms unitAssignment_count_both

#print axioms unitAssignment_count_side
end CatalanCore.Uniform.Content.Generic.UR
