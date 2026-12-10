module
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherLeadingSchurNative
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldAssembly
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotNative
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCount
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherAmbientCross
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherProjectedTransport
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL Matrix

def armHigherProjectedFarPacket (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (z : GaussField.GaussK p Unit) (R C : ArmHigherResidualType)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length) : Prop :=
  let v := GaussField.gaussVal p Unit
  let A := armHigherBorderedMatrix D M n deleted p Q z
  let wr := ((armHigherBorderedLabels D M n deleted p Q true).getD i.val (0,false)).1
  let wc := ((armHigherBorderedLabels D M n deleted p Q false).getD j.val (0,false)).1
  let ev := Polynomial.eval₂RingHom (algebraMap ℚ (GaussField.GaussK p Unit)) z
  let dr := ev (armHigherPivotDet D M (p%armConductor D) ((p : ℚ)/n) Q R.cell R.parity)
  let dc := ev (armHigherPivotDet D M (p%armConductor D) ((p : ℚ)/n) Q C.cell C.parity)
  let vr := armHigherProjectDigits D M (p%armConductor D) ((p : ℚ)/n) Q true R
  let vc := armHigherProjectDigits D M (p%armConductor D) ((p : ℚ)/n) Q false C
  let wedge (a b : Polynomial ℚ × Polynomial ℚ) := a.1*b.2-a.2*b.1
  let leading := ev (wedge vr.leading vc.leading)
  let first := ev (wedge vr.leading vc.first+wedge vr.first vc.leading)
  v dr = 0 ∧ v dc = 0 ∧ 0 ≤ v leading ∧ 0 ≤ v first ∧
    (∃ alpha beta : GaussField.GaussK p Unit,
      0 ≤ v alpha ∧ 0 ≤ v beta ∧
      (2 : WithTop ℤ) ≤ v (dr^2*dc^2*
        (((wc : ℤ)-(wr : ℤ) : ℤ) : GaussField.GaussK p Unit)*A i j /
          (p : GaussField.GaussK p Unit) - alpha*leading -
            (p : GaussField.GaussK p Unit)*(alpha*first+beta*leading)))


/-- The landed all-residue leading source, including normalized integrality. -/
def armHigherProjectedPrefixLeading (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p B : ℕ) [Fact p.Prime] : Prop :=
  ∀ (ω j : ℕ), ω<p → j*p+ω≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
    ∀ derivative : Bool,
      (1 : WithTop ℤ)≤GaussField.gaussVal p Unit
        ((p:GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0)*
          (armHigherNativePrefix D M n derivative (j*p+ω):GaussField.GaussK p Unit)-
          (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) ((ω:ℚ)/n) j false derivative:
            GaussField.GaussK p Unit)) ∧
      0≤GaussField.gaussVal p Unit
        ((p:GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0)*
          (armHigherNativePrefix D M n derivative (j*p+ω):GaussField.GaussK p Unit))

/-- The two P6 branches compose to the literal shared projected packet. -/
theorem armHigherProjectedPacket_of_far (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (z : GaussField.GaussK p Unit)
    (a : Fin (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.length)
    (b : Fin (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.length)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length)
    (ha : armHigherBorderedRowType D M n deleted p Q i=some a)
    (hb : armHigherBorderedColType D M n deleted p Q j=some b)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hpodd : p%2=1)
    (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (hRange : armHigherPivotTypeRange D M ((p:ℚ)/n) Q≤p)
    (hUnit : GaussField.gaussVal p Unit (armHigherBorderedPivotMatrix D M n p Q z).det=0)
    (hAmbient : armHigherLeadingSchurNativeAmbient D M n deleted p Q z)
    (hFar : armHigherProjectedFarPacket D M n deleted p Q z
      ((armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.get a)
      ((armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.get b) i j) :
    armHigherProjectedPacket D M n deleted p Q z
      ((armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.get a)
      ((armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.get b) i j := by
  obtain ⟨hdr,hdc,hl,hf,hfar⟩ := hFar
  exact ⟨hdr,hdc,hl,hf,hfar,armHigherLeadingSchur_native D M n deleted p Q z a b i j
    ha hb hSupport hn hpodd m hEven hRange hUnit hAmbient⟩

private theorem projectedNative_node_lt (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hMode : M.Covers D.shifts) (n p B : ℕ) (deleted : List ℕ) (Q : ArmHigherPivotShape)
    (hn : 0<n) (hp : 0<p) (side : Bool)
    (hPhysical : ⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/((p:ℚ)/n)⌋₊+1≤B)
    (hPivot : Q.principalPeriods+Q.alternatingPeriods≤B)
    (w : ℕ) (hw : w∈armHigherBorderedPivotLabels M n p Q side ++
      ((armHigherBorderedLabels D M n deleted p Q side).filter fun a => !a.2).map Prod.fst) :
    w<B*p := by
  rcases List.mem_append.mp hw with hw | hw
  · exact (pivotCount_pivot_label_lt Q p ((n+armModeMoveAt M n 1)%2 == 0) side w hw).trans_le
      (Nat.mul_le_mul_right p hPivot)
  · obtain ⟨a,ha,he⟩ := List.mem_map.mp hw
    have h := pivotCount_residual_period_lt D M hMode n deleted p Q side a.1 a.2 hn hp
      (List.mem_filter.mp ha).1
    have hB : armHigherPivotTypeRange D M ((p:ℚ)/n) Q≤B := max_le hPhysical hPivot
    apply (Nat.div_lt_iff_lt_mul hp).mp
    rw [← he]
    exact h.trans_le hB

/-- The analytic leading-prefix producer and AmbientCross supply every raw
leading entry required by the near branch, including off-residue zeros. -/
theorem armHigherProjectedNative_leading_of_prefix (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hMode : M.Covers D.shifts) (n p B : ℕ) [Fact p.Prime] (deleted : List ℕ)
    (Q : ArmHigherPivotShape) (hSupport : armHigherStructuredSupport D)
    (hn : 0<n) (he : Q.probeDegree≤1) (hB : B≤p)
    (hPhysical : ⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/((p:ℚ)/n)⌋₊+1≤B)
    (hPivot : Q.principalPeriods+Q.alternatingPeriods≤B)
    (hPrefix : armHigherProjectedPrefixLeading D M n p B) :
    armHigherLeadingSchurNativeAmbient D M n deleted p Q (betaGaussX p) := by
  let K := GaussField.GaussK p Unit
  let v := GaussField.gaussVal p Unit
  have hp : p.Prime := Fact.out
  have hpv := gaussVal_padicVal p Unit
  have hP : v (p:K)=1 := by rw [hpv.nat p hp.pos,Nat.Prime.multiplicity_self]; rfl
  have hSpan (r ω : ℕ) (hr : r<B) (hω : ω<p) :
      r*p+ω≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p := by
    have hh : r*p+ω<B*p := by nlinarith
    omega
  have hIntegral := armHigherBordered_ambient_integral_of_prefix v D M hMode n p B deleted Q
    (betaGaussX p) hSupport hn hp hpv hP (translatedLownerGaussProbe_beta p).1 hB hPhysical hPivot
    (fun r hr ω hω d => (hPrefix ω r hω (hSpan r ω hr hω) d).2)
  have hCross := armHigherAmbientCross_native D M n p Q B hSupport he
    (fun ω r d hω hr hspan => (hPrefix ω r hω hspan d).1)
  intro w hw t ht
  have hwB := projectedNative_node_lt D M hMode n p B deleted Q hn hp.pos true hPhysical hPivot w hw
  have htB := projectedNative_node_lt D M hMode n p B deleted Q hn hp.pos false hPhysical hPivot t ht
  have hwdiv : w/p<B := (Nat.div_lt_iff_lt_mul hp.pos).mpr hwB
  have htdiv : t/p<B := (Nat.div_lt_iff_lt_mul hp.pos).mpr htB
  have hwspan : w/p*p+w%p≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p := hSpan _ _ hwdiv (Nat.mod_lt _ hp.pos)
  have htspan : t/p*p+t%p≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p := hSpan _ _ htdiv (Nat.mod_lt _ hp.pos)
  have hwrep : w/p*p+w%p=w := by nlinarith only [Nat.mod_add_div w p]
  have htrep : t/p*p+t%p=t := by nlinarith only [Nat.mod_add_div t p]
  refine ⟨hIntegral w hw t ht,?_⟩
  by_cases hres : w%p=t%p
  · have h := hCross.1 (w%p) (w/p) (t/p) (Nat.mod_lt _ hp.pos)
      (hwdiv.trans_le hB) (htdiv.trans_le hB) hwspan (by simpa only [hres] using htspan)
    rw [← hres] at htrep
    rw [hwrep,htrep] at h
    simpa only [hres,ite_true] using h
  · have h := hCross.2 (w%p) (t%p) (w/p) (t/p) (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos)
      hres (hwdiv.trans_le hB) (htdiv.trans_le hB) hwspan htspan
    rw [hwrep,htrep] at h
    have hwload : 0≤v (armHigherNativeLeadingLoad D M n p w : K) := by
      have hsource := hPrefix (w%p) (w/p) (Nat.mod_lt _ hp.pos) hwspan false
      rw [hwrep] at hsource
      exact edgeFar_integral_of_congr v _ _ hsource.2 hsource.1
    have htload : 0≤v (armHigherNativeLeadingLoad D M n p t : K) := by
      have hsource := hPrefix (t%p) (t/p) (Nat.mod_lt _ hp.pos) htspan false
      rw [htrep] at hsource
      exact edgeFar_integral_of_congr v _ _ hsource.2 hsource.1
    have hden : v ((t:K)-(w:K))=0 := ambient_node_unit v hpv w t hres
    have hMain : (1 : WithTop ℤ)≤v
        ((p:K)*((armHigherNativeLeadingLoad D M n p t:K)-
          (armHigherNativeLeadingLoad D M n p w:K))/((t:K)-(w:K))) := by
      rw [div_eq_mul_inv,AddValuation.map_mul,AddValuation.map_mul,AddValuation.map_inv,
        hden,neg_zero,add_zero,hP]
      exact le_add_of_nonneg_right (v.map_le_sub htload hwload)
    have hRaw : (1 : WithTop ℤ)≤v (armHigherBorderedAmbient D M n p Q (betaGaussX p) w t) := by
      have hh := v.map_le_add ((by norm_num : (1:WithTop ℤ)≤2).trans h) hMain
      simpa only [armHigherNativeLeadingLoad,sub_add_cancel] using hh
    simpa only [hres,ite_false,sub_zero] using hRaw

#print axioms armHigherProjectedPacket_of_far
#print axioms armHigherProjectedNative_leading_of_prefix
def armHigherPivotFarConclusion (D : TranslatedArmDesign) (M : TranslatedArmMode) : Prop :=
  ∃ (offset : ℕ) (L : ℝ), 0 < L ∧
      ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      0 < n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
      ∀ Q ∈ armHigherPivots D M (p%armConductor D) ((p : ℚ)/n),
      armHigherPivotAdmitted D M (p%armConductor D) ((p : ℚ)/n) Q →
      GaussField.gaussVal p Unit
        (armHigherBorderedPivotMatrix D M n p Q (betaGaussX p)).det = 0 →
      ∀ (R C : ArmHigherResidualType)
        (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length),
      (∃ a, armHigherBorderedRowType D M n deleted p Q i = some a ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) Q).1.get a = R) →
      (∃ b, armHigherBorderedColType D M n deleted p Q j = some b ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) Q).2.get b = C) →
      armHigherProjectedFarPacket D M n deleted p Q (betaGaussX p) R C i j


/-- The public leading source already has exactly the prefix packet used here. -/
theorem armHigherProjectedPrefixLeading_eventually (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (hSupport : armHigherStructuredSupport D) (B : ℕ) :
    ∃ L : ℝ, 0<L ∧ ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      0<n → L*n<(p:ℝ)^2 → armHigherProjectedPrefixLeading D M n p B := by
  exact armHigherNativePrefix_leading D hD M hM hSupport B

private theorem projectedNative_cutoffs (A B : ℝ) (hA : 0<A) (hB : 0<B) (C : ℕ) :
    ∃ L : ℝ, 0<L ∧ ∀ n p : ℕ, 0<n → L*n<(p:ℝ)^2 →
      A*n<(p:ℝ)^2 ∧ B*n<(p:ℝ)^2 ∧ C<p ∧ 2<p := by
  let R := max C 2
  let L := max A (max B ((R:ℝ)^2))
  have hAL : A≤L := le_max_left _ _
  have hBL : B≤L := (le_max_left B ((R:ℝ)^2)).trans (le_max_right A _)
  have hRL : (R:ℝ)^2≤L := (le_max_right B ((R:ℝ)^2)).trans (le_max_right A _)
  refine ⟨L,hA.trans_le hAL,?_⟩
  intro n p hn hLarge
  have hRp := armHigherFold_primeCutoff R n p L hn hRL hLarge
  exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right hAL (Nat.cast_nonneg _)) hLarge,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hBL (Nat.cast_nonneg _)) hLarge,
    (le_max_left C 2).trans_lt hRp,(le_max_right C 2).trans_lt hRp⟩

/-- The exact uniform Q transport conclusion from only the unfinished far
producer; the leading source and the complete near branch are discharged. -/
theorem armHigherPivotProjectedConclusion_of_far (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes)
    (hFar : armHigherPivotFarConclusion D M) : armHigherPivotProjectedConclusion D M := by
  classical
  by_cases hSupport : armHigherStructuredSupport D
  · obtain ⟨offset,Lf,hLf,hFarAt⟩ := hFar
    let B := armHigherPivotPeriodBound M
    obtain ⟨Ll,hLl,hLeading⟩ := armHigherProjectedPrefixLeading_eventually D hD M hM hSupport B
    obtain ⟨L,hL,hCutoff⟩ := projectedNative_cutoffs Lf Ll hLf hLl B
    refine ⟨offset,L,hL,?_⟩
    intro k p inst
    dsimp only
    intro hn hLarge hEnd hConductor hBad deleted hdel hvalid Q hQ hAdmit hUnit R C i j hr hc
    have hp : p.Prime := Fact.out
    obtain ⟨hLargeFar,hLargeLeading,hBp,hp2⟩ := hCutoff (armScale D k) p hn hLarge
    have hpodd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega : p≠2)
    have hMode := hD.2.2.2.2.2 M hM
    have hPhysical₀ := armHigherPhysicalPeriods_le D M hMode (armHigherPivots_lower D M
      (p%armConductor D) ((p:ℚ)/armScale D k) hQ)
    have hPhysical : ⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/((p:ℚ)/armScale D k)⌋₊+1≤B := by
      omega
    have hPivot := armHigherPivotPeriods_le D M (p%armConductor D) ((p:ℚ)/armScale D k) hQ
    obtain ⟨he,m,hEven⟩ := armHigherPivots_shape D M (p%armConductor D) ((p:ℚ)/armScale D k) hQ
    have hRaw := armHigherProjectedNative_leading_of_prefix D M hMode (armScale D k) p B deleted Q
      hSupport hn he hBp.le hPhysical hPivot (hLeading k p hn hLargeLeading)
    have hFarPacket := hFarAt k p hn hLargeFar hEnd hConductor hBad deleted hdel hvalid
      Q hQ hAdmit hUnit R C i j hr hc
    obtain ⟨a,ha,rfl⟩ := hr
    obtain ⟨b,hb,rfl⟩ := hc
    exact armHigherProjectedPacket_of_far D M (armScale D k) deleted p Q (betaGaussX p) a b i j
      ha hb hSupport hn hpodd m hEven ((max_le hPhysical hPivot).trans hBp.le) hUnit hRaw hFarPacket
  · refine ⟨0,1,by norm_num,?_⟩
    intro k p inst
    dsimp only
    intro hn hLarge hEnd hConductor hBad deleted hdel hvalid Q hQ
    exact False.elim (hSupport (armHigherPivots_guard D M (p%armConductor D) ((p:ℚ)/armScale D k) hQ).1)

#print axioms armHigherProjectedPrefixLeading_eventually
#print axioms armHigherPivotProjectedConclusion_of_far
def armHigherFoldFarTransportConclusion (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] : Prop :=
  let u := p%armConductor D
  let x : ℚ := (p : ℚ)/n
  let Q := armHigherFoldShape M x
  ∀ (R C : ArmHigherResidualType)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length),
    (∃ a, armHigherBorderedRowType D M n deleted p Q i = some a ∧
      (armHigherPivotTypes D M u x Q).1.get a = R) →
    (∃ b, armHigherBorderedColType D M n deleted p Q j = some b ∧
      (armHigherPivotTypes D M u x Q).2.get b = C) →
    armHigherProjectedFarPacket D M n deleted p Q (betaGaussX p) R C i j

def armHigherFoldProjectedConclusion (D : TranslatedArmDesign) (M : TranslatedArmMode) : Prop :=
  armHigherStructuredSupport D → armHigherOrder D=2 →
      ∃ L : ℝ, 0 < L ∧ ∀ (offset k p : ℕ) [Fact p.Prime],
        let n := armScale D k
        let u := p%armConductor D
        let x : ℚ := (p : ℚ)/n
        0<n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
        p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
        ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted,t<n) →
        armHigherFoldGuard D M u x →
          armHigherPivotAdmitted D M u x (armHigherFoldShape M x) →
          GaussField.gaussVal p Unit
            (armHigherBorderedPivotMatrix D M n p (armHigherFoldShape M x) (betaGaussX p)).det=0 →
          armHigherFoldAnalyticPacket D M n deleted p →
          armHigherFoldGoodAmbient D M n deleted p → armHigherFoldCrossAmbient D M n p →
          armHigherFoldTransportConclusion D M n deleted p

def armHigherFoldFarConclusion (D : TranslatedArmDesign) (M : TranslatedArmMode) : Prop :=
  armHigherStructuredSupport D → armHigherOrder D=2 →
      ∃ L : ℝ, 0 < L ∧ ∀ (offset k p : ℕ) [Fact p.Prime],
        let n := armScale D k
        let u := p%armConductor D
        let x : ℚ := (p : ℚ)/n
        0<n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
        p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
        ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted,t<n) →
        armHigherFoldGuard D M u x →
          armHigherPivotAdmitted D M u x (armHigherFoldShape M x) →
          GaussField.gaussVal p Unit
            (armHigherBorderedPivotMatrix D M n p (armHigherFoldShape M x) (betaGaussX p)).det=0 →
          armHigherFoldAnalyticPacket D M n deleted p →
          armHigherFoldGoodAmbient D M n deleted p → armHigherFoldCrossAmbient D M n p →
          armHigherFoldFarTransportConclusion D M n deleted p


/-- The exact F-assembly transport hypothesis from the far producer alone.
All raw leading prefixes, near ambient entries, and the full near branch are
composed directly at the fixed common cutoff. -/
theorem armHigherFoldProjectedConclusion_of_far (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes)
    (hFar : armHigherFoldFarConclusion D M) : armHigherFoldProjectedConclusion D M := by
  intro hSupport hH
  obtain ⟨Lf,hLf,hFarAt⟩ := hFar hSupport hH
  let B := armHigherFoldPeriodBound M
  obtain ⟨Ll,hLl,hLeading⟩ := armHigherProjectedPrefixLeading_eventually D hD M hM hSupport B
  obtain ⟨L,hL,hCutoff⟩ := projectedNative_cutoffs Lf Ll hLf hLl B
  refine ⟨L,hL,?_⟩
  intro offset k p inst
  dsimp only
  intro hn hLarge hEnd hConductor hBad deleted hdel hvalid hF hAdmit hUnit hAnalytic hGood hCross
  have hp : p.Prime := Fact.out
  obtain ⟨hLargeFar,hLargeLeading,hBp,hp2⟩ := hCutoff (armScale D k) p hn hLarge
  have hpodd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega : p≠2)
  let n := armScale D k
  let x : ℚ := (p:ℚ)/n
  let Q := armHigherFoldShape M x
  have hMode := hD.2.2.2.2.2 M hM
  have hPeriods := armHigherFoldPeriods_le D M hMode hF.2.2.1
  have hRaw := armHigherProjectedNative_leading_of_prefix D M hMode n p B deleted Q hSupport hn
    (by simp [Q,armHigherFoldShape]) hBp.le hPeriods.2 hPeriods.1 (hLeading k p hn hLargeLeading)
  have hFarTransport := hFarAt offset k p hn hLargeFar hEnd hConductor hBad deleted hdel hvalid
    hF hAdmit hUnit hAnalytic hGood hCross
  intro R C i j hr hc
  have hFarPacket := hFarTransport R C i j hr hc
  obtain ⟨a,ha,rfl⟩ := hr
  obtain ⟨b,hb,rfl⟩ := hc
  exact armHigherProjectedPacket_of_far D M n deleted p Q (betaGaussX p) a b i j ha hb hSupport hn
    hpodd (⌊2*armModeRankSuffix M/x⌋₊/2) rfl ((max_le hPeriods.2 hPeriods.1).trans hBp.le)
    hUnit hRaw hFarPacket

#print axioms armHigherFoldProjectedConclusion_of_far

/-- The existing good-residue value/derivative two-digit source. -/
def armHigherProjectedPrefixDigits (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p B : ℕ) [Fact p.Prime] : Prop :=
  ∀ (I : ArmHigherResidueCell) (ω j : ℕ),
    I∈armHigherResidueCells D M (p%armConductor D) ((p:ℚ)/n) → ω<p →
    (ω:ℤ)∉armHigherPivotBadResidues D M n p deleted →
    I.lo<(ω:ℚ)/n → (ω:ℚ)/n<I.hi →
    j*p+ω≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
    ∀ derivative : Bool,
      (2 : WithTop ℤ)≤GaussField.gaussVal p Unit
        ((p:GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0)*
          (armHigherNativePrefix D M n derivative (j*p+ω):GaussField.GaussK p Unit)-
          (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid I) j false derivative:
            GaussField.GaussK p Unit)-
          (p:GaussField.GaussK p Unit)*
            (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid I) j true derivative:
              GaussField.GaussK p Unit))

/-- Scalar branch (a) in the corrected two raw-prefix source interface.
The conclusion is only the far part of the shared packet. -/
def armHigherProjectedFarFromPrefixes (D : TranslatedArmDesign) (M : TranslatedArmMode) : Prop :=
  ∀ (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape) (B m : ℕ),
    M.Covers D.shifts → armHigherStructuredSupport D → 0<n → p%2=1 →
    deleted.length≤D.depth → (∀ t∈deleted,t<n) → Q.probeDegree≤1 →
    Q.alternatingPeriods=2*m → B≤p →
    ⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/((p:ℚ)/n)⌋₊+1≤B →
    Q.principalPeriods+Q.alternatingPeriods≤B →
    armHigherPivotAdmitted D M (p%armConductor D) ((p:ℚ)/n) Q →
    GaussField.gaussVal p Unit (armHigherBorderedPivotMatrix D M n p Q (betaGaussX p)).det=0 →
    armHigherProjectedPrefixLeading D M n p B → armHigherProjectedPrefixDigits D M n deleted p B →
    ∀ (R C : ArmHigherResidualType)
      (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length),
      (∃ a, armHigherBorderedRowType D M n deleted p Q i=some a ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.get a=R) →
      (∃ b, armHigherBorderedColType D M n deleted p Q j=some b ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.get b=C) →
      armHigherProjectedFarPacket D M n deleted p Q (betaGaussX p) R C i j

theorem armHigherProjectedPrefixDigits_eventually (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (hSupport : armHigherStructuredSupport D) (B : ℕ) :
    ∃ L : ℝ, 0<L ∧ ∀ (offset k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      0<n → L*n<(p:ℝ)^2 → p≤n*armModePrimeEnd D M →
      p∉armConductorPrimes D → p∉armHigherBad D M offset n →
      ∀ deleted : List ℕ, armHigherProjectedPrefixDigits D M n deleted p B := by
  exact armHigherNativePrefix_digits D hD M hM hSupport B

/-- The uniform Q far input is supplied by the scalar point producer using
both built prefix sources, with every proof-only cutoff absorbed. -/
theorem armHigherPivotFarConclusion_of_prefixes (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (hFar : armHigherProjectedFarFromPrefixes D M) :
    armHigherPivotFarConclusion D M := by
  classical
  by_cases hSupport : armHigherStructuredSupport D
  · let B := armHigherPivotPeriodBound M
    obtain ⟨Ll,hLl,hLeading⟩ := armHigherProjectedPrefixLeading_eventually D hD M hM hSupport B
    obtain ⟨Ld,hLd,hDigits⟩ := armHigherProjectedPrefixDigits_eventually D hD M hM hSupport B
    obtain ⟨L,hL,hCutoff⟩ := projectedNative_cutoffs Ll Ld hLl hLd B
    refine ⟨0,L,hL,?_⟩
    intro k p inst
    dsimp only
    intro hn hLarge hEnd hConductor hBad deleted hdel hvalid Q hQ hAdmit hUnit R C i j hr hc
    have hp : p.Prime := Fact.out
    obtain ⟨hLargeLeading,hLargeDigits,hBp,hp2⟩ := hCutoff (armScale D k) p hn hLarge
    have hpodd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega : p≠2)
    have hMode := hD.2.2.2.2.2 M hM
    have hPhysical₀ := armHigherPhysicalPeriods_le D M hMode (armHigherPivots_lower D M
      (p%armConductor D) ((p:ℚ)/armScale D k) hQ)
    have hPhysical : ⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/((p:ℚ)/armScale D k)⌋₊+1≤B := by omega
    have hPivot := armHigherPivotPeriods_le D M (p%armConductor D) ((p:ℚ)/armScale D k) hQ
    obtain ⟨he,m,hEven⟩ := armHigherPivots_shape D M (p%armConductor D) ((p:ℚ)/armScale D k) hQ
    exact hFar (armScale D k) deleted p Q B m hMode hSupport hn hpodd hdel hvalid he hEven hBp.le
      hPhysical hPivot hAdmit hUnit (hLeading k p hn hLargeLeading)
      (hDigits 0 k p hn hLargeDigits hEnd hConductor hBad deleted) R C i j hr hc
  · refine ⟨0,1,by norm_num,?_⟩
    intro k p inst
    dsimp only
    intro hn hLarge hEnd hConductor hBad deleted hdel hvalid Q hQ
    exact False.elim (hSupport (armHigherPivots_guard D M (p%armConductor D) ((p:ℚ)/armScale D k) hQ).1)

/-- The folded far input is the same scalar point producer, with no source
packet or raw ambient fact left unproved. -/
theorem armHigherFoldFarConclusion_of_prefixes (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (hFar : armHigherProjectedFarFromPrefixes D M) :
    armHigherFoldFarConclusion D M := by
  intro hSupport hH
  let B := armHigherFoldPeriodBound M
  obtain ⟨Ll,hLl,hLeading⟩ := armHigherProjectedPrefixLeading_eventually D hD M hM hSupport B
  obtain ⟨Ld,hLd,hDigits⟩ := armHigherProjectedPrefixDigits_eventually D hD M hM hSupport B
  obtain ⟨L,hL,hCutoff⟩ := projectedNative_cutoffs Ll Ld hLl hLd B
  refine ⟨L,hL,?_⟩
  intro offset k p inst
  dsimp only
  intro hn hLarge hEnd hConductor hBad deleted hdel hvalid hF hAdmit hUnit hAnalytic hGood hCross
  have hp : p.Prime := Fact.out
  obtain ⟨hLargeLeading,hLargeDigits,hBp,hp2⟩ := hCutoff (armScale D k) p hn hLarge
  have hpodd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega : p≠2)
  let n := armScale D k
  let x : ℚ := (p:ℚ)/n
  let Q := armHigherFoldShape M x
  have hMode := hD.2.2.2.2.2 M hM
  have hPeriods := armHigherFoldPeriods_le D M hMode hF.2.2.1
  intro R C i j hr hc
  exact hFar n deleted p Q B (⌊2*armModeRankSuffix M/x⌋₊/2) hMode hSupport hn hpodd hdel hvalid
    (by simp [Q,armHigherFoldShape]) rfl hBp.le hPeriods.2 hPeriods.1 hAdmit hUnit
    (hLeading k p hn hLargeLeading) (hDigits offset k p hn hLargeDigits hEnd hConductor hBad deleted)
    R C i j hr hc

/-- Final generic-Q P6 composer: only the unfinished scalar far source
producer is an explicit hypothesis. -/
theorem armHigherPivotProjectedConclusion_of_prefixes_far (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (hFar : armHigherProjectedFarFromPrefixes D M) :
    armHigherPivotProjectedConclusion D M :=
  armHigherPivotProjectedConclusion_of_far D hD M hM
    (armHigherPivotFarConclusion_of_prefixes D hD M hM hFar)

/-- Final folded P6 composer in exactly the rank assembly's hypothesis type. -/
theorem armHigherFoldProjectedConclusion_of_prefixes_far (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (hFar : armHigherProjectedFarFromPrefixes D M) :
    armHigherFoldProjectedConclusion D M :=
  armHigherFoldProjectedConclusion_of_far D hD M hM
    (armHigherFoldFarConclusion_of_prefixes D hD M hM hFar)

#print axioms armHigherProjectedPrefixDigits_eventually
#print axioms armHigherPivotFarConclusion_of_prefixes
#print axioms armHigherFoldFarConclusion_of_prefixes
#print axioms armHigherPivotProjectedConclusion_of_prefixes_far
#print axioms armHigherFoldProjectedConclusion_of_prefixes_far
end CatalanCore.Uniform.Content.Generic.UR

