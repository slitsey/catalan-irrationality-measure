module
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherProjectedPacketNative
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherProjectedPacketNative
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherProjectedTransport
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits
set_option autoImplicit false
set_option maxHeartbeats 1600000
@[expose] public section
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL Copied

/-- Scalar's point producer, in exactly its posted native coordinates. -/
def ArmHigherProjectedFarPoint (D : TranslatedArmDesign) (M : TranslatedArmMode) : Prop :=
  ∀ (n : ℕ) (deleted : List ℕ) (p B : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (a : Fin (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.length)
    (b : Fin (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.length)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length)
    (ha : armHigherBorderedRowType D M n deleted p Q i=some a)
    (hb : armHigherBorderedColType D M n deleted p Q j=some b)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp3 : 3≤p) (hpodd : p%2=1)
    (m : ℕ) (hEven : Q.alternatingPeriods=2*m) (he : Q.probeDegree≤1)
    (hQ : Q.principalPeriods+Q.alternatingPeriods≤B)
    (hCap : armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p<p^2)
    (hUnit : GaussField.gaussVal p Unit (armHigherBorderedPivotMatrix D M n p Q (betaGaussX p)).det=0)
    (hLeading :
      ∀ (ω j : ℕ), ω<p → j*p+ω≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p → ∀ derivative : Bool,
        (1 : WithTop ℤ)≤GaussField.gaussVal p Unit
          ((p:GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0)*
            (armHigherNativePrefix D M n derivative (j*p+ω):GaussField.GaussK p Unit)-
            (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) ((ω:ℚ)/n) j false derivative:GaussField.GaussK p Unit)) ∧
        0≤GaussField.gaussVal p Unit ((p:GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0)*
          (armHigherNativePrefix D M n derivative (j*p+ω):GaussField.GaussK p Unit)))
    (hGood :
      ∀ (I : ArmHigherResidueCell) (ω j : ℕ), I∈armHigherResidueCells D M (p%armConductor D) ((p:ℚ)/n) →
        ω<p → (ω:ℤ)∉armHigherPivotBadResidues D M n p deleted → I.lo<(ω:ℚ)/n → (ω:ℚ)/n<I.hi →
        j*p+ω≤armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p → ∀ derivative : Bool,
        (2 : WithTop ℤ)≤GaussField.gaussVal p Unit
          ((p:GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0)*
            (armHigherNativePrefix D M n derivative (j*p+ω):GaussField.GaussK p Unit)-
            (armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid I) j false derivative:GaussField.GaussK p Unit)-
            (p:GaussField.GaussK p Unit)*(armHigherPrefixDigit D M (p%armConductor D) ((p:ℚ)/n)
              (armHigherCellMid I) j true derivative:GaussField.GaussK p Unit))),
    let K := GaussField.GaussK p Unit
    let v := GaussField.gaussVal p Unit
    let z := betaGaussX p
    let R := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.get a
    let C := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.get b
    let A := armHigherBorderedMatrix D M n deleted p Q z
    let wr := ((armHigherBorderedLabels D M n deleted p Q true).getD i.val (0,false)).1
    let wc := ((armHigherBorderedLabels D M n deleted p Q false).getD j.val (0,false)).1
    let ev := Polynomial.eval₂RingHom (algebraMap ℚ K) z
    let dr := ev (armHigherPivotDet D M (p%armConductor D) ((p:ℚ)/n) Q R.cell R.parity)
    let dc := ev (armHigherPivotDet D M (p%armConductor D) ((p:ℚ)/n) Q C.cell C.parity)
    let vr := armHigherProjectDigits D M (p%armConductor D) ((p:ℚ)/n) Q true R
    let vc := armHigherProjectDigits D M (p%armConductor D) ((p:ℚ)/n) Q false C
    let wedge (x y : Polynomial ℚ × Polynomial ℚ) := x.1*y.2-x.2*y.1
    let leading := ev (wedge vr.leading vc.leading)
    let first := ev (wedge vr.leading vc.first+wedge vr.first vc.leading)
    v dr=0 ∧ v dc=0 ∧ 0≤v leading ∧ 0≤v first ∧
      ∃ alpha beta : K, 0≤v alpha ∧ 0≤v beta ∧
        (2 : WithTop ℤ)≤v (dr^2*dc^2*((((wc:ℤ)-(wr:ℤ)):ℤ):K)*A i j/(p:K)-
          alpha*leading-(p:K)*(alpha*first+beta*leading))

private theorem projectedFar_cap (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hSupport : armHigherStructuredSupport D) (B n p : ℕ) (hn : 0<n)
    (hBulk : (8*(armModePrimeEnd D M+B+2))^2*n<p^2) :
    armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p<p^2 ∧ 2<p := by
  obtain ⟨top,htop,htop1,htopH⟩ := hSupport.2.1
  have htopBound := (armModeHeight_bounds D M n hn top htop).2
  rw [htop1] at htopBound
  norm_num at htopBound
  obtain ⟨hEp,hSmall,hp2⟩ := armHigherPrefixBulk_arithmetic (armModePrimeEnd D M) B n p hn hBulk
  constructor
  · have hle : armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p≤
        4*armModePrimeEnd D M*n+2*B*p+1 := by nlinarith only [htopBound]
    exact hle.trans_lt hSmall
  · exact hp2

/-- The two uniform prefix producers and the native point theorem share a single bulk cutoff. -/
theorem armHigherProjectedFarUniform_of_point (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (hSupport : armHigherStructuredSupport D)
    (hPoint : ArmHigherProjectedFarPoint D M) (B : ℕ) :
    ∃ L : ℝ, 0<L ∧ ∀ (offset k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      0<n → L*n<(p:ℝ)^2 → p≤n*armModePrimeEnd D M →
      p∉armConductorPrimes D → p∉armHigherBad D M offset n →
      ∀ deleted : List ℕ, deleted.length≤D.depth → (∀ t∈deleted,t<n) →
      ∀ (Q : ArmHigherPivotShape) (m : ℕ), Q.alternatingPeriods=2*m →
      Q.principalPeriods+Q.alternatingPeriods≤B → Q.probeDegree≤1 →
      GaussField.gaussVal p Unit (armHigherBorderedPivotMatrix D M n p Q (betaGaussX p)).det=0 →
      ∀ (R C : ArmHigherResidualType)
        (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length),
      (∃ a, armHigherBorderedRowType D M n deleted p Q i=some a ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.get a=R) →
      (∃ b, armHigherBorderedColType D M n deleted p Q j=some b ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.get b=C) →
      armHigherProjectedFarPacket D M n deleted p Q (betaGaussX p) R C i j := by
  obtain ⟨Ll,hLl,hLeading⟩ := armHigherNativePrefix_leading D hD M hM hSupport B
  obtain ⟨Ld,hLd,hDigits⟩ := armHigherNativePrefix_digits D hD M hM hSupport B
  let T := 8*(armModePrimeEnd D M+B+2)
  let L : ℝ := max Ll (max Ld ((T:ℝ)^2))
  have hLlL : Ll≤L := le_max_left _ _
  have hLdL : Ld≤L := (le_max_left _ _).trans (le_max_right _ _)
  have hTL : (T:ℝ)^2≤L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,hLl.trans_le hLlL,?_⟩
  intro offset k p inst
  dsimp only
  intro hn hLarge hEnd hConductor hBad deleted hdel hvalid Q m hEven hQ he hUnit R C i j hr hc
  have hl : Ll*armScale D k<(p:ℝ)^2 :=
    (mul_le_mul_of_nonneg_right hLlL (Nat.cast_nonneg _)).trans_lt hLarge
  have hd : Ld*armScale D k<(p:ℝ)^2 :=
    (mul_le_mul_of_nonneg_right hLdL (Nat.cast_nonneg _)).trans_lt hLarge
  have ht : (T:ℝ)^2*armScale D k<(p:ℝ)^2 :=
    (mul_le_mul_of_nonneg_right hTL (Nat.cast_nonneg _)).trans_lt hLarge
  have htNat : T^2*armScale D k<p^2 := by exact_mod_cast ht
  obtain ⟨hCap,hp2⟩ := projectedFar_cap D M hSupport B (armScale D k) p hn htNat
  have hp : p.Prime := Fact.out
  have hpodd : p%2=1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  obtain ⟨a,ha,rfl⟩ := hr
  obtain ⟨b,hb,rfl⟩ := hc
  exact hPoint (armScale D k) deleted p B Q a b i j ha hb hSupport hn (by omega) hpodd
    m hEven he hQ hCap hUnit (hLeading k p hn hl)
    (hDigits offset k p hn hd hEnd hConductor hBad deleted)


/-- The admitted-pivot form of the uniform theorem; admission supplies a square tail. -/
theorem armHigherProjectedTransport_native_of_point (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (hSupport : armHigherStructuredSupport D)
    (hPoint : ArmHigherProjectedFarPoint D M) (B : ℕ) :
    ∃ L : ℝ, 0<L ∧ ∀ (offset k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      0<n → L*n<(p:ℝ)^2 → p≤n*armModePrimeEnd D M →
      p∉armConductorPrimes D → p∉armHigherBad D M offset n →
      ∀ deleted : List ℕ, deleted.length≤D.depth → (∀ t∈deleted,t<n) →
      ∀ Q : ArmHigherPivotShape, Q.principalPeriods+Q.alternatingPeriods≤B → Q.probeDegree≤1 →
      armHigherPivotAdmitted D M (p%armConductor D) ((p:ℚ)/n) Q →
      GaussField.gaussVal p Unit (armHigherBorderedPivotMatrix D M n p Q (betaGaussX p)).det=0 →
      ∀ (R C : ArmHigherResidualType)
        (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length),
      (∃ a, armHigherBorderedRowType D M n deleted p Q i=some a ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.get a=R) →
      (∃ b, armHigherBorderedColType D M n deleted p Q j=some b ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.get b=C) →
      armHigherProjectedFarPacket D M n deleted p Q (betaGaussX p) R C i j := by
  obtain ⟨L,hL,hFar⟩ := armHigherProjectedFarUniform_of_point D hD M hM hSupport hPoint B
  refine ⟨L,hL,?_⟩
  intro offset k p inst
  dsimp only
  intro hn hLarge hEnd hConductor hBad deleted hdel hvalid Q hQ he hAdmit hUnit R C i j hr hc
  have hp : p.Prime := Fact.out
  have hx : (0:ℚ)<(p:ℚ)/armScale D k :=
    div_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hn)
  obtain ⟨I,hI,hIr⟩ := armHigherResidueCells_cover D M (p%armConductor D) hx 0 le_rfl hx
  have hSquare : (armHigherPivotPeriods Q false).2.length=(armHigherPivotPeriods Q false).1.length := by
    simpa only [armHigherLocalPivot] using (hAdmit I hI false).1
  obtain ⟨m,hEven⟩ := edgeFarPivot_even_of_square Q false hSquare
  exact hFar offset k p hn hLarge hEnd hConductor hBad deleted hdel hvalid Q m hEven hQ he
    hUnit R C i j hr hc

/-- The exact generic-pivot uniform input consumed by the Q composer. -/
theorem armHigherPivotFarConclusion_of_point (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (hPoint : ArmHigherProjectedFarPoint D M) :
    armHigherPivotFarConclusion D M := by
  classical
  by_cases hSupport : armHigherStructuredSupport D
  · obtain ⟨L,hL,hFar⟩ := armHigherProjectedTransport_native_of_point D hD M hM hSupport
      hPoint (armHigherPivotPeriodBound M)
    refine ⟨0,L,hL,?_⟩
    intro k p inst
    dsimp only
    intro hn hLarge hEnd hConductor hBad deleted hdel hvalid Q hQ hAdmit hUnit R C i j hr hc
    obtain ⟨he,m,hEven⟩ := armHigherPivots_shape D M (p%armConductor D) ((p:ℚ)/armScale D k) hQ
    exact hFar 0 k p hn hLarge hEnd hConductor hBad deleted hdel hvalid Q
      (armHigherPivotPeriods_le D M _ _ hQ) he hAdmit hUnit R C i j hr hc
  · refine ⟨0,1,by norm_num,?_⟩
    intro k p inst
    dsimp only
    intro hn hLarge hEnd hConductor hBad deleted hdel hvalid Q hQ
    exact False.elim (hSupport (armHigherPivots_guard D M _ _ hQ).1)

/-- The exact folded uniform input consumed by the F composer. -/
theorem armHigherFoldFarConclusion_of_point (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (hPoint : ArmHigherProjectedFarPoint D M) :
    armHigherFoldFarConclusion D M := by
  intro hSupport hH
  obtain ⟨L,hL,hFar⟩ := armHigherProjectedTransport_native_of_point D hD M hM hSupport
    hPoint (armHigherFoldPeriodBound M)
  refine ⟨L,hL,?_⟩
  intro offset k p inst
  dsimp only
  intro hn hLarge hEnd hConductor hBad deleted hdel hvalid hF hAdmit hUnit hAnalytic hGood hCross
  have hMode := hD.2.2.2.2.2 M hM
  have hPeriods := armHigherFoldPeriods_le D M hMode hF.2.2.1
  exact hFar offset k p hn hLarge hEnd hConductor hBad deleted hdel hvalid
    (armHigherFoldShape M ((p:ℚ)/armScale D k)) hPeriods.1 (by simp [armHigherFoldShape]) hAdmit hUnit


/-- Uniform native P6(a) with the actual scalar point producer discharged. -/
theorem armHigherProjectedTransport_native (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (hSupport : armHigherStructuredSupport D)
    (B : ℕ) :
    ∃ L : ℝ, 0<L ∧ ∀ (offset k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      0<n → L*n<(p:ℝ)^2 → p≤n*armModePrimeEnd D M →
      p∉armConductorPrimes D → p∉armHigherBad D M offset n →
      ∀ deleted : List ℕ, deleted.length≤D.depth → (∀ t∈deleted,t<n) →
      ∀ Q : ArmHigherPivotShape, Q.principalPeriods+Q.alternatingPeriods≤B → Q.probeDegree≤1 →
      armHigherPivotAdmitted D M (p%armConductor D) ((p:ℚ)/n) Q →
      GaussField.gaussVal p Unit (armHigherBorderedPivotMatrix D M n p Q (betaGaussX p)).det=0 →
      ∀ (R C : ArmHigherResidualType)
        (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length),
      (∃ a, armHigherBorderedRowType D M n deleted p Q i=some a ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.get a=R) →
      (∃ b, armHigherBorderedColType D M n deleted p Q j=some b ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.get b=C) →
      armHigherProjectedFarPacket D M n deleted p Q (betaGaussX p) R C i j :=
  armHigherProjectedTransport_native_of_point D hD M hM hSupport
    (armHigherProjectedTransport_point D M) B

/-- Unconditional Q far producer, with all analytic prefix cutoffs discharged. -/
theorem armHigherPivotFarConclusion_native (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) : armHigherPivotFarConclusion D M :=
  armHigherPivotFarConclusion_of_point D hD M hM (armHigherProjectedTransport_point D M)

/-- Unconditional F far producer, with all analytic prefix cutoffs discharged. -/
theorem armHigherFoldFarConclusion_native (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) : armHigherFoldFarConclusion D M :=
  armHigherFoldFarConclusion_of_point D hD M hM (armHigherProjectedTransport_point D M)

end CatalanCore.Uniform.Content.Generic.UR
