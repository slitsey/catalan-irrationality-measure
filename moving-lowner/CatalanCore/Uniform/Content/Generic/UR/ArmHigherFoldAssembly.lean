module
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldNative
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldWeight
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotAssembly
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherAmbientCross
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL
open scoped BigOperators

abbrev armHigherFoldProjectedPacket (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (z : GaussField.GaussK p Unit) (R C : ArmHigherResidualType)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length) : Prop :=
  armHigherProjectedPacket D M n deleted p Q z R C i j


abbrev armHigherFoldCountResult (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (B : ℕ) (ur uc : List ℕ) : Prop :=
  armHigherPivotCountResult D M n deleted p Q B ur uc


private theorem foldAssembly_balance (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (x : ℚ) (hp : 0<p) (hpodd : p%2=1) :
    (armHigherBorderedPivotLabels M n p (armHigherFoldShape M x) false).length =
      (armHigherBorderedPivotLabels M n p (armHigherFoldShape M x) true).length := by
  exact armHigherPivotNative_square_of_even D M n p 0 x (armHigherFoldShape M x)
    hp hpodd ⟨_,rfl⟩


theorem armHigherFold_native_at_of (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) [Fact p.Prime] (deleted : List ℕ)
    (hFold : armHigherFoldGuard D M (p%armConductor D) ((p : ℚ)/n))
    (hpodd : p%2 = 1)
    (hUnit : GaussField.gaussVal p Unit
      (armHigherBorderedPivotMatrix D M n p (armHigherFoldShape M ((p : ℚ)/n)) (betaGaussX p)).det = 0)
    (hAmbient :
      ∀ w ∈ armHigherBorderedPivotLabels M n p (armHigherFoldShape M ((p : ℚ)/n)) true ++
          ((armHigherBorderedLabels D M n deleted p (armHigherFoldShape M ((p : ℚ)/n)) true).filter
            fun a => !a.2).map Prod.fst,
      ∀ t ∈ armHigherBorderedPivotLabels M n p (armHigherFoldShape M ((p : ℚ)/n)) false ++
          ((armHigherBorderedLabels D M n deleted p (armHigherFoldShape M ((p : ℚ)/n)) false).filter
            fun a => !a.2).map Prod.fst,
        0 ≤ GaussField.gaussVal p Unit
          (armHigherBorderedAmbient D M n p (armHigherFoldShape M ((p : ℚ)/n)) (betaGaussX p) w t))
    (hTransport : ∀ (R C : ArmHigherResidualType)
      (i j : Fin (armHigherBorderedLabels D M n deleted p (armHigherFoldShape M ((p : ℚ)/n)) true).length),
      (∃ a, armHigherBorderedRowType D M n deleted p (armHigherFoldShape M ((p : ℚ)/n)) i = some a ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) (armHigherFoldShape M ((p : ℚ)/n))).1.get a = R) →
      (∃ b, armHigherBorderedColType D M n deleted p (armHigherFoldShape M ((p : ℚ)/n)) j = some b ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) (armHigherFoldShape M ((p : ℚ)/n))).2.get b = C) →
      armHigherFoldProjectedPacket D M n deleted p (armHigherFoldShape M ((p : ℚ)/n)) (betaGaussX p) R C i j)
    (hCharge : ∃ ur uc : List ℕ,
      armHigherFeasible D M (p%armConductor D) ((p : ℚ)/n) (armHigherFoldShape M ((p : ℚ)/n)) ur uc ∧
      armHigherPivotCharge D M (p%armConductor D) ((p : ℚ)/n) (armHigherFoldShape M ((p : ℚ)/n)) ur uc ≤
        -armHigherFold D M (p%armConductor D) ((p : ℚ)/n))
    (hCount : ∀ ur uc : List ℕ,
      armHigherFeasible D M (p%armConductor D) ((p : ℚ)/n) (armHigherFoldShape M ((p : ℚ)/n)) ur uc →
      armHigherFoldCountResult D M n deleted p (armHigherFoldShape M ((p : ℚ)/n))
        (armHigherFoldPeriodBound M) ur uc) :
    ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
      (n : ℝ)*armHigherFold D M (p%armConductor D) (((p : ℚ)/n : ℚ) : ℝ)-
        (armHigherFoldDebit D M : ℝ) ≤ w := by
  classical
  let x : ℚ := (p : ℚ)/n
  let u := p%armConductor D
  let Q := armHigherFoldShape M x
  let v := GaussField.gaussVal p Unit
  have hp : p.Prime := Fact.out
  have hAdmit := armHigherFold_admitted D M u x hFold.1.1 hFold.2.1 hFold.1.2.2.1
  have hPeriods := armHigherFoldPeriods_le D M hFold.1.2.1 hFold.2.2.1
  have hBalance := foldAssembly_balance D M n p x hp.pos hpodd
  have hSquare := armHigherBorderedLabels_length D M n deleted p Q hBalance
  have hIntegral := armHigherBordered_integral v D M n deleted p Q (betaGaussX p)
    hBalance hSquare hAmbient hUnit
  obtain ⟨ur,uc,hFeasible,hPrice⟩ := hCharge
  have hEdge : ∀ (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length) a b,
      armHigherBorderedRowType D M n deleted p Q i = some a →
      armHigherBorderedColType D M n deleted p Q j = some b →
      ((((armHigherOrder D+1 : ℕ) : ℤ) -
        (armHigherPivotWeight D M u x Q ((armHigherPivotTypes D M u x Q).1.get a)
          ((armHigherPivotTypes D M u x Q).2.get b) : ℤ)) : WithTop ℤ) ≤
        v (armHigherBorderedMatrix D M n deleted p Q (betaGaussX p) i j) := by
    intro i j a b ha hb
    exact armHigherBordered_edge_of_transport D M n deleted p Q (betaGaussX p) _ _ i j hAdmit
      ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ hUnit (hIntegral i j)
      (hTransport _ _ i j ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩)
  have hRead := armHigherPivot_charge_at_of D M n p deleted Q (armHigherFoldPeriodBound M)
    hFold.1.1 (by simp [Q,armHigherFoldShape]) hBalance ur uc hFeasible hPeriods.2 hPeriods.1
    hUnit hIntegral hEdge
    (by
      intro hi he
      simpa only [armHigherPivotCountPotential,armHigherResidualDebit] using
        armHigherPivotFeasible_det v D M u x Q ur uc hFeasible _ _ _ hi he)
    (hCount ur uc hFeasible)
  obtain ⟨w,hw,hlower⟩ := hRead
  have hdebit : armHigherPivotCountDebit D M (armHigherFoldPeriodBound M) =
      300*armHigherFoldPeriodBound M*(2*D.depth+68) := by
    unfold armHigherPivotCountDebit armHigherResidualCountError
    rw [hFold.2.1]
    ring
  rw [hdebit] at hlower
  exact ⟨w,hw,armHigherFold_read_of_charge D M u n x _ w hPrice hlower⟩


/-- The analytic prefix packet requested by FoldNative and the corrected P6.
Its four components are normalized integrality, leading digits on whole cells,
leading digits at every residue point, and the existing good-residue two digits. -/
def armHigherFoldAnalyticPacket (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] : Prop :=
  let K := GaussField.GaussK p Unit
  let v := GaussField.gaussVal p Unit
  let B := armHigherFoldPeriodBound M
  let u := p%armConductor D
  let x : ℚ := (p : ℚ)/n
  (∀ r < B, ∀ ω < p, ∀ derivative : Bool,
    0 ≤ v ((p : K)^(armHigherOrder D+if derivative then 1 else 0) *
      (armHigherNativePrefix D M n derivative (r*p+ω) : K))) ∧
  (∀ I ∈ armHigherResidueCells D M u x, ∀ r < B, ∀ ω < p, ∀ derivative : Bool,
    (1 : WithTop ℤ) ≤ v ((p : K)^(armHigherOrder D+if derivative then 1 else 0) *
      (armHigherNativePrefix D M n derivative (r*p+ω) : K) -
      (armHigherPrefixDigit D M u x (armHigherCellMid I) r false derivative : K))) ∧
  (∀ (ω j : ℕ) (derivative : Bool), ω < p → j < p →
    j*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
    (1 : WithTop ℤ) ≤ v ((p : K)^(armHigherOrder D+if derivative then 1 else 0) *
      (armHigherNativePrefix D M n derivative (j*p+ω) : K) -
      (armHigherPrefixDigit D M u x ((ω : ℚ)/n) j false derivative : K))) ∧
  (∀ (I : ArmHigherResidueCell) (ω j : ℕ),
    I ∈ armHigherResidueCells D M u x → ω < p →
    (ω : ℤ) ∉ armHigherPivotBadResidues D M n p deleted →
    I.lo < (ω : ℚ)/n → (ω : ℚ)/n < I.hi →
    j*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
    ∀ derivative : Bool,
      (2 : WithTop ℤ) ≤ v ((p : K)^(armHigherOrder D+if derivative then 1 else 0) *
        (armHigherNativePrefix D M n derivative (j*p+ω) : K) -
        (armHigherPrefixDigit D M u x (armHigherCellMid I) j false derivative : K) -
        (p : K)*(armHigherPrefixDigit D M u x (armHigherCellMid I) j true derivative : K)))

/-- The good-residue ambient part of the existing fibre producer. -/
def armHigherFoldGoodAmbient (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] : Prop :=
  let K := GaussField.GaussK p Unit
  let v := GaussField.gaussVal p Unit
  let B := armHigherFoldPeriodBound M
  let u := p%armConductor D
  let x : ℚ := (p : ℚ)/n
  let Q := armHigherFoldShape M x
  let ev := Polynomial.eval₂RingHom (algebraMap ℚ K) (betaGaussX p)
  ∀ (I : ArmHigherResidueCell) (ω a b : ℕ),
    I ∈ armHigherResidueCells D M u x → ω < p →
    (ω : ℤ) ∉ armHigherPivotBadResidues D M n p deleted →
    I.lo < (ω : ℚ)/n → (ω : ℚ)/n < I.hi → a < p → b < p →
    a*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
    b*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
    (2 : WithTop ℤ) ≤ v (armHigherBorderedAmbient D M n p Q (betaGaussX p) (a*p+ω) (b*p+ω) -
      ev (armHigherPivotEntry D M u x Q I false a b) -
      (p : K)*ev (armHigherPivotEntry D M u x Q I true a b))

/-- All actual ambient entries needed for the integral bordered Schur matrix. -/
def armHigherFoldAmbientIntegral (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] : Prop :=
  let Q := armHigherFoldShape M ((p : ℚ)/n)
  ∀ w ∈ armHigherBorderedPivotLabels M n p Q true ++
      ((armHigherBorderedLabels D M n deleted p Q true).filter fun a => !a.2).map Prod.fst,
    ∀ t ∈ armHigherBorderedPivotLabels M n p Q false ++
      ((armHigherBorderedLabels D M n deleted p Q false).filter fun a => !a.2).map Prod.fst,
      0 ≤ GaussField.gaussVal p Unit (armHigherBorderedAmbient D M n p Q (betaGaussX p) w t)

/-- The typed pair conclusion of P6, retaining the same-residue clause needed by P2. -/
def armHigherFoldTransportConclusion (D : TranslatedArmDesign) (M : TranslatedArmMode)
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
    armHigherFoldProjectedPacket D M n deleted p Q (betaGaussX p) R C i j

def armHigherFoldWeightFact (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) : Prop :=
  ∀ (R C : ArmHigherResidualType),
    R.cell ∈ armHigherResidueCells D M u x → C.cell ∈ armHigherResidueCells D M u x →
    armHigherPivotWeight D M u x (armHigherFoldShape M x) R C ≤
      (if R.cell = C.cell ∧ R.parity = C.parity then 3
       else if R.period = C.period ∧ R.border = C.border ∧ R.parity ≠ C.parity then
         (if D.shifts.contains (1/2) then
           (if (armHigherCellMid R.cell < x/2 ↔ armHigherCellMid C.cell < x/2) then 0 else 1)
          else 0)
       else 2)

def armHigherFoldClipFact (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) : Prop :=
  ∀ lo hi : ℚ,
    ((armHigherResidueCells D M u x).map (fun I => max 0 (min I.hi hi-max I.lo lo))).sum =
      max 0 (min x hi-max 0 lo)

private theorem foldAssembly_period_unit {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) {p : ℕ} (hpv : PAdicVal v p)
    (i j : ℕ) (hi : i < p) (hj : j < p) (hij : i ≠ j) : v ((j : K)-i) = 0 := by
  exact armHigherFoldPeriod_unit v hpv i j hi hj hij

/-- The built fibre comparison turns the good prefix part of the analytic
packet into the good ambient part of P6. -/
theorem armHigherFold_goodAmbient_of_prefix (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime]
    (hSupport : armHigherStructuredSupport D)
    (hPacket : armHigherFoldAnalyticPacket D M n deleted p) :
    armHigherFoldGoodAmbient D M n deleted p := by
  have hp : p.Prime := Fact.out
  dsimp only [armHigherFoldGoodAmbient]
  intro I ω a b hI hω hGood hlo hhi ha hb hwa hwb
  apply armHigherNativeAmbient_digits_of_prefix (GaussField.gaussVal p Unit) D M n p
    (p%armConductor D) ((p : ℚ)/n) _ I (betaGaussX p) ω a b hSupport
    (by simp [armHigherFoldShape]) (Nat.cast_ne_zero.mpr hp.ne_zero)
  · exact fun hab => foldAssembly_period_unit _ (gaussVal_padicVal p Unit) a b ha hb hab
  · intro r hr derivative
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact hPacket.2.2.2 I ω _ hI hω hGood hlo hhi hwa derivative
    · exact hPacket.2.2.2 I ω _ hI hω hGood hlo hhi hwb derivative


/-- The all-residue raw ambient pair, exactly the corrected AmbientCross conclusion. -/
def armHigherFoldCrossAmbient (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) [Fact p.Prime] : Prop :=
  let Q := armHigherFoldShape M ((p : ℚ)/n)
  let B := armHigherFoldPeriodBound M
  let K := GaussField.GaussK p Unit
  let v := GaussField.gaussVal p Unit
  let ev := Polynomial.eval₂RingHom (algebraMap ℚ K) (betaGaussX p)
  (∀ (ω a b : ℕ), ω < p → a < p → b < p →
    a*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
    b*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
    (1 : WithTop ℤ) ≤ v
      (armHigherBorderedAmbient D M n p Q (betaGaussX p) (a*p+ω) (b*p+ω) -
        ev (armHigherPivotEntry D M (p%armConductor D) ((p : ℚ)/n) Q
          (armHigherAmbientPointCell n ω) false a b))) ∧
  (∀ (ω ν a b : ℕ), ω < p → ν < p → ω ≠ ν → a < p → b < p →
    a*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
    b*p+ν ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
    (2 : WithTop ℤ) ≤ v
      (armHigherBorderedAmbient D M n p Q (betaGaussX p) (a*p+ω) (b*p+ν) -
        (p : K)*((armHigherPrefixDigit D M (p%armConductor D) ((p : ℚ)/n)
          ((ν : ℚ)/n) b false false : K) -
          (armHigherPrefixDigit D M (p%armConductor D) ((p : ℚ)/n)
            ((ω : ℚ)/n) a false false : K)) /
            (((b*p+ν : ℕ) : K)-((a*p+ω : ℕ) : K))))

theorem armHigherFold_crossAmbient_of_prefix (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime]
    (hSupport : armHigherStructuredSupport D)
    (hPacket : armHigherFoldAnalyticPacket D M n deleted p) :
    armHigherFoldCrossAmbient D M n p := by
  exact armHigherAmbientCross_native D M n p (armHigherFoldShape M ((p : ℚ)/n))
    (armHigherFoldPeriodBound M) hSupport (by simp [armHigherFoldShape]) hPacket.2.2.1

/-- The per-mode part of the v2 native F target. -/
def armHigherFoldNativeMode (D : TranslatedArmDesign) (M : TranslatedArmMode) : Prop :=
  ∃ (offset : ℕ) (L : ℝ), 0 < L ∧ ∀ (k p : ℕ) [Fact p.Prime],
    let n := armScale D k
    let u := (p : ZMod (armConductor D))
    let x : ℚ := (p : ℚ)/n
    0 < n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
    p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
    ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted,t<n) →
      armHigherFoldGuard D M u.val (x : ℝ) →
      ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
        (n : ℝ)*armHigherFold D M u.val (x : ℝ)-(armHigherFoldDebit D M : ℝ) ≤ w

private theorem foldAssembly_vacuous (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hNo : ∀ u : ℕ, ∀ x : ℚ, ¬ armHigherFoldGuard D M u x) :
    armHigherFoldNativeMode D M := by
  refine ⟨0,1,by norm_num,?_⟩
  intro k p inst
  dsimp only
  intro hn hLarge hEnd hConductor hBad deleted hdel hvalid hF
  exact (hNo _ _ ((armHigherFoldGuard_cast D M _ _).mp hF)).elim


/-- The landed prefix producers supply the complete fold/P6 analytic packet.
No analytic comparison is assumed by this composition lemma. -/
theorem armHigherFold_analytic_packets (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D=2) :
    ∃ L : ℝ, 0<L ∧ ∀ (offset k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      0<n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ deleted : List ℕ, armHigherFoldAnalyticPacket D M n deleted p := by
  obtain ⟨L0,hL0,hFold⟩ := armHigherFoldNative_prefix_packets D hD M hM hSupport hH
  obtain ⟨L1,hL1,hLeading⟩ := armHigherNativePrefix_leading D hD M hM hSupport
    (armHigherFoldPeriodBound M)
  obtain ⟨L2,hL2,hDigits⟩ := armHigherNativePrefix_digits D hD M hM hSupport
    (armHigherFoldPeriodBound M)
  let L : ℝ := max L0 (max L1 L2)
  have h0 : L0≤L := by dsimp only [L]; exact le_max_left _ _
  have h1 : L1≤L := by dsimp only [L]; exact le_max_of_le_right (le_max_left _ _)
  have h2 : L2≤L := by dsimp only [L]; exact le_max_of_le_right (le_max_right _ _)
  refine ⟨L,lt_of_lt_of_le hL0 h0,?_⟩
  intro offset k p inst
  dsimp only
  intro hn hLarge hEnd hConductor hBad deleted
  have hWindow (l : ℝ) (hl : l≤L) : l*(armScale D k : ℝ) < (p : ℝ)^2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) hLarge
  obtain ⟨hIntegral,hCell⟩ := hFold k p hn (hWindow L0 h0)
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [hH] using hIntegral
  · simpa only [hH] using hCell
  · intro ω j derivative hω hj hspan
    exact (hLeading k p hn (hWindow L1 h1) ω j hω hspan derivative).1
  · exact hDigits offset k p hn (hWindow L2 h2) hEnd hConductor hBad deleted


/-- The built normalized prefix packet and the shared Q/F node-range bridge
discharge the entire extended ambient rectangle for F. -/
theorem armHigherFold_ambient_integral (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D=2) :
    ∃ L : ℝ, 0<L ∧ ∀ (offset k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let u := p%armConductor D
      let x : ℚ := (p : ℚ)/n
      0<n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted,t<n) →
      armHigherFoldGuard D M u x → armHigherFoldAmbientIntegral D M n deleted p := by
  have hMCover := hD.2.2.2.2.2 M hM
  obtain ⟨L0,hL0,hPrefix⟩ := armHigherFoldNative_prefix_packets D hD M hM hSupport hH
  let B := armHigherFoldPeriodBound M
  let L : ℝ := max L0 ((B : ℝ)^2)
  have h0 : L0≤L := by dsimp only [L]; exact le_max_left _ _
  have hB : (B : ℝ)^2≤L := by dsimp only [L]; exact le_max_right _ _
  refine ⟨L,lt_of_lt_of_le hL0 h0,?_⟩
  intro offset k p inst
  dsimp only
  intro hn hLarge hEnd hConductor hBad deleted hdel hvalid hF
  let n := armScale D k
  let u := p%armConductor D
  let x : ℚ := (p : ℚ)/n
  have hSourceLarge : L0*n < (p : ℝ)^2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg n)) hLarge
  have hBp : B<p := armHigherFold_primeCutoff B n p L hn hB hLarge
  have hPackets := hPrefix k p hn hSourceLarge
  have hPeriods := armHigherFoldPeriods_le D M hMCover hF.2.2.1
  have hp : p.Prime := Fact.out
  have hpv := gaussVal_padicVal p Unit
  have hP : GaussField.gaussVal p Unit (p : GaussField.GaussK p Unit)=1 := by
    rw [hpv.nat p hp.pos,Nat.Prime.multiplicity_self]
    rfl
  apply armHigherBordered_ambient_integral_of_prefix (GaussField.gaussVal p Unit)
    D M hMCover n p B deleted (armHigherFoldShape M x) (betaGaussX p)
    hSupport hn hp hpv hP (translatedLownerGaussProbe_beta p).1 hBp.le hPeriods.2 hPeriods.1
  simpa only [hH] using hPackets.1


/-- Native F, v2, from the explicitly unfinished producer interfaces.
All determinant, edge, integral-Schur, unit-cutoff and scalar-price bridges
are the built components; no F read or edge lower bound is an input. -/
theorem armHigherFold_native_of_packets (D : TranslatedArmDesign) (hD : D.Covers)
    (hPrefix : ∀ M ∈ D.modes, armHigherStructuredSupport D → armHigherOrder D=2 →
      ∃ L : ℝ, 0 < L ∧ ∀ (offset k p : ℕ) [Fact p.Prime],
        let n := armScale D k
        let u := p%armConductor D
        let x : ℚ := (p : ℚ)/n
        0<n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
        p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
        ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted,t<n) →
        armHigherFoldGuard D M u x →
          armHigherFoldAnalyticPacket D M n deleted p)
    (hAmbient : ∀ M ∈ D.modes, armHigherStructuredSupport D → armHigherOrder D=2 →
      ∃ L : ℝ, 0 < L ∧ ∀ (offset k p : ℕ) [Fact p.Prime],
        let n := armScale D k
        let u := p%armConductor D
        let x : ℚ := (p : ℚ)/n
        0<n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
        p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
        ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted,t<n) →
        armHigherFoldGuard D M u x →
          armHigherFoldAmbientIntegral D M n deleted p)
    (hTransport : ∀ M ∈ D.modes, armHigherStructuredSupport D → armHigherOrder D=2 →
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
          armHigherFoldTransportConclusion D M n deleted p)
    (hCount : ∀ M ∈ D.modes, ∀ (n p : ℕ) [Fact p.Prime],
      ∀ (deleted : List ℕ), 0<n → p%2=1 → deleted.length ≤ D.depth →
      (∀ t ∈ deleted,t<n) → ∀ (Q : ArmHigherPivotShape) (B : ℕ) (ur uc : List ℕ),
      armHigherPivotAdmitted D M (p%armConductor D) ((p : ℚ)/n) Q →
      armHigherFeasible D M (p%armConductor D) ((p : ℚ)/n) Q ur uc →
      ⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/((p : ℚ)/n)⌋₊+1 ≤ B →
      Q.principalPeriods+Q.alternatingPeriods ≤ B →
      armHigherFoldCountResult D M n deleted p Q B ur uc)
    (hCharge : ∀ M ∈ D.modes, ∀ (u : ℕ) (x : ℚ),
      armHigherFoldGuard D M u x →
      armHigherPivotAdmitted D M u x (armHigherFoldShape M x) →
      armHigherFoldWeightFact D M u x → armHigherFoldClipFact D M u x →
      ∃ ur uc : List ℕ,
        armHigherFeasible D M u x (armHigherFoldShape M x) ur uc ∧
        armHigherPivotCharge D M u x (armHigherFoldShape M x) ur uc ≤ -armHigherFold D M u x) :
    ∀ M ∈ D.modes, ∃ (offset : ℕ) (L : ℝ), 0<L ∧
      ∀ (k p : ℕ) [Fact p.Prime],
        let n := armScale D k
        let u := (p : ZMod (armConductor D))
        let x : ℚ := (p : ℚ)/n
        0<n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
        p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
        ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted,t<n) →
          armHigherFoldGuard D M u.val (x : ℝ) →
          ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
            (n : ℝ)*armHigherFold D M u.val (x : ℝ)-(armHigherFoldDebit D M : ℝ) ≤ w := by
  classical
  intro M hM
  change armHigherFoldNativeMode D M
  by_cases hSupport : armHigherStructuredSupport D
  · by_cases hH : armHigherOrder D=2
    · have hMCover : M.Covers D.shifts := hD.2.2.2.2.2 M hM
      obtain ⟨LP,hLP,hPrefix⟩ := hPrefix M hM hSupport hH
      obtain ⟨LA,hLA,hAmbient⟩ := hAmbient M hM hSupport hH
      obtain ⟨LT,hLT,hTransport⟩ := hTransport M hM hSupport hH
      obtain ⟨C,hUnit⟩ := armHigherFoldNative_pivot_eventually_unit_of_integral_prefix
        D M hMCover hSupport hH
      let B := armHigherFoldPeriodBound M
      let L : ℝ := max 1 (max LP (max LA (max LT (max ((C : ℝ)^2) ((B : ℝ)^2)))))
      have hL : 0<L := by
        dsimp only [L]
        exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hLP' : LP ≤ L := by
        dsimp only [L]
        exact le_max_of_le_right (le_max_left _ _)
      have hLA' : LA ≤ L := by
        dsimp only [L]
        exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      have hLT' : LT ≤ L := by
        dsimp only [L]
        exact le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_left _ _)))
      have hC' : (C : ℝ)^2 ≤ L := by
        dsimp only [L]
        exact le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
      have hB' : (B : ℝ)^2 ≤ L := by
        dsimp only [L]
        exact le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
      refine ⟨0,L,hL,?_⟩
      intro k p inst
      dsimp only
      intro hn hLarge hEnd hConductor hBad deleted hdel hvalid hFreal
      let n := armScale D k
      let u := p%armConductor D
      let x : ℚ := (p : ℚ)/n
      have hFq : armHigherFoldGuard D M u x := by
        simpa only [ZMod.val_natCast] using (armHigherFoldGuard_cast D M _ _).mp hFreal
      have hWindow (l : ℝ) (hl : l≤L) : l*n < (p : ℝ)^2 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n)) hLarge
      have hCp : C<p := armHigherFold_primeCutoff C n p L hn hC' hLarge
      have hBp : B<p := armHigherFold_primeCutoff B n p L hn hB' hLarge
      have hp : p.Prime := Fact.out
      have hB33 : 33≤B := by dsimp [B,armHigherFoldPeriodBound]; omega
      have hpodd : p%2=1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
      have packet := hPrefix 0 k p hn (hWindow LP hLP') hEnd hConductor hBad
        deleted hdel hvalid hFq
      have hAdmit := armHigherFold_admitted D M u x hSupport hH hFq.1.2.2.1
      have hPivotUnit := hUnit u x hFq.2.2.1 n p hCp hBp
        (by simpa only [hH] using packet.1)
        (by simpa only [hH] using packet.2.1)
      have hRawAmbient := hAmbient 0 k p hn (hWindow LA hLA') hEnd hConductor hBad
        deleted hdel hvalid hFq
      have hGood := armHigherFold_goodAmbient_of_prefix D M n deleted p hSupport packet
      have hCross := armHigherFold_crossAmbient_of_prefix D M n deleted p hSupport packet
      have hProjected := hTransport 0 k p hn (hWindow LT hLT') hEnd hConductor hBad
        deleted hdel hvalid hFq hAdmit hPivotUnit packet hGood hCross
      have hWeight : armHigherFoldWeightFact D M u x := by
        intro R S hR hS
        exact armHigherFold_weight D M u x hFq hAdmit R S hR hS
      have hClip : armHigherFoldClipFact D M u x := by
        intro lo hi
        simpa only [armHigherClipWidth] using
          armHigherResidueCells_clip_sum D M u x lo hi hFq.1.2.2.1
      have hPrice := hCharge M hM u x hFq hAdmit hWeight hClip
      have hPeriods := armHigherFoldPeriods_le D M hMCover hFq.2.2.1
      have hCountAt : ∀ ur uc : List ℕ,
          armHigherFeasible D M u x (armHigherFoldShape M x) ur uc →
          armHigherFoldCountResult D M n deleted p (armHigherFoldShape M x) B ur uc := by
        intro ur uc hf
        exact hCount M hM n p deleted hn hpodd hdel hvalid _ B ur uc hAdmit hf
          hPeriods.2 hPeriods.1
      have result := armHigherFold_native_at_of D M n p deleted hFq hpodd hPivotUnit
        hRawAmbient hProjected hPrice hCountAt
      simpa only [ZMod.val_natCast] using result
    · apply foldAssembly_vacuous D M
      intro u x hf
      exact hH hf.2.1
  · apply foldAssembly_vacuous D M
    intro u x hf
    exact hSupport hf.1.1


/-- Native F v2 from exactly the remaining ambient, P6, P4 and P5 producers.
The analytic prefix packet is discharged by the built signed-prefix results. -/
theorem armHigherFold_native_of_count (D : TranslatedArmDesign) (hD : D.Covers)
    (hTransport : ∀ M ∈ D.modes, armHigherStructuredSupport D → armHigherOrder D=2 →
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
          armHigherFoldTransportConclusion D M n deleted p)
    (hCount : ∀ M ∈ D.modes, ∀ (n p : ℕ) [Fact p.Prime],
      ∀ (deleted : List ℕ), 0<n → p%2=1 → deleted.length ≤ D.depth →
      (∀ t ∈ deleted,t<n) → ∀ (Q : ArmHigherPivotShape) (B : ℕ) (ur uc : List ℕ),
      armHigherPivotAdmitted D M (p%armConductor D) ((p : ℚ)/n) Q →
      armHigherFeasible D M (p%armConductor D) ((p : ℚ)/n) Q ur uc →
      ⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/((p : ℚ)/n)⌋₊+1 ≤ B →
      Q.principalPeriods+Q.alternatingPeriods ≤ B →
      armHigherFoldCountResult D M n deleted p Q B ur uc)
    (hCharge : ∀ M ∈ D.modes, ∀ (u : ℕ) (x : ℚ),
      armHigherFoldGuard D M u x →
      armHigherPivotAdmitted D M u x (armHigherFoldShape M x) →
      armHigherFoldWeightFact D M u x → armHigherFoldClipFact D M u x →
      ∃ ur uc : List ℕ,
        armHigherFeasible D M u x (armHigherFoldShape M x) ur uc ∧
        armHigherPivotCharge D M u x (armHigherFoldShape M x) ur uc ≤ -armHigherFold D M u x) :
    ∀ M ∈ D.modes, ∃ (offset : ℕ) (L : ℝ), 0<L ∧
      ∀ (k p : ℕ) [Fact p.Prime],
        let n := armScale D k
        let u := (p : ZMod (armConductor D))
        let x : ℚ := (p : ℚ)/n
        0<n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
        p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
        ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted,t<n) →
          armHigherFoldGuard D M u.val (x : ℝ) →
          ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
            (n : ℝ)*armHigherFold D M u.val (x : ℝ)-(armHigherFoldDebit D M : ℝ) ≤ w := by
  apply armHigherFold_native_of_packets D hD
  · intro M hM hSupport hH
    obtain ⟨L,hL,hPacket⟩ := armHigherFold_analytic_packets D hD M hM hSupport hH
    refine ⟨L,hL,?_⟩
    intro offset k p inst
    dsimp only
    intro hn hLarge hEnd hConductor hBad deleted hdel hvalid hF
    exact hPacket offset k p hn hLarge hEnd hConductor hBad deleted
  · exact fun M hM hSupport hH => armHigherFold_ambient_integral D hD M hM hSupport hH
  · exact hTransport
  · exact hCount
  · exact hCharge

/-- Native F v2 with the built P4 native count theorem discharged.
Only the unfinished P6 projected transport and P5 fold-price inputs remain. -/
theorem armHigherFold_native_of (D : TranslatedArmDesign) (hD : D.Covers)
    (hTransport : ∀ M ∈ D.modes, armHigherStructuredSupport D → armHigherOrder D=2 →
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
          armHigherFoldTransportConclusion D M n deleted p)
    (hCharge : ∀ M ∈ D.modes, ∀ (u : ℕ) (x : ℚ),
      armHigherFoldGuard D M u x →
      armHigherPivotAdmitted D M u x (armHigherFoldShape M x) →
      armHigherFoldWeightFact D M u x → armHigherFoldClipFact D M u x →
      ∃ ur uc : List ℕ,
        armHigherFeasible D M u x (armHigherFoldShape M x) ur uc ∧
        armHigherPivotCharge D M u x (armHigherFoldShape M x) ur uc ≤ -armHigherFold D M u x) :
    ∀ M ∈ D.modes, ∃ (offset : ℕ) (L : ℝ), 0<L ∧
      ∀ (k p : ℕ) [Fact p.Prime],
        let n := armScale D k
        let u := (p : ZMod (armConductor D))
        let x : ℚ := (p : ℚ)/n
        0<n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
        p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
        ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted,t<n) →
          armHigherFoldGuard D M u.val (x : ℝ) →
          ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
            (n : ℝ)*armHigherFold D M u.val (x : ℝ)-(armHigherFoldDebit D M : ℝ) ≤ w := by
  apply armHigherFold_native_of_count D hD hTransport
  · intro M hM n p inst deleted hn hpodd hdel hvalid Q B ur uc hAdmit hFeasible hphysical hpivot
    exact armHigherPivot_count_native D hD M hM n p deleted hn hpodd hdel hvalid
      Q B ur uc hAdmit hFeasible hphysical hpivot
  · exact hCharge

end CatalanCore.Uniform.Content.Generic.UR
