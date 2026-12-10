module
public import CatalanCore.Uniform.Root.G239.Curve.RankBallAll
public import CatalanCore.Uniform.Root.G239.Curve.RankExpressionsMeaning
public import CatalanCore.Uniform.Root.G239.Curve.RankNarrowRoots
public import CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanks.PhysicalExtremal
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve.RankAnchors
open RankExpression AlgebraicData CatalanCore.Uniform.Decay.Machine.Eval

def inputBalls : Fin 3 → Fin 5 → FBall := ![input0,input1,input2]
def coefficientBalls : Fin 3 → Fin 4 → FBall := ![coefficient0,coefficient1,coefficient2]
def sturmDBalls : Fin 3 → FBall := ![sturm0 2,sturm1 2,sturm2 2]
def sturmEBalls : Fin 3 → FBall := ![sturm0 3,sturm1 3,sturm2 3]
def sturmBalls (k : Fin 3) : Fin 4 → FBall :=
  ![coefficientBalls k 0,coefficientBalls k 1,sturmDBalls k,sturmEBalls k]
def qBalls : Fin 3 → FBall := ![rankQ0,rankQ1,rankQ2]
def sBalls : Fin 3 → FBall := ![rankS0,rankS1,rankS2]

theorem rank_scale_pos : 0 < scale := by norm_num [scale]

theorem coefficient_checked (k : Fin 3) (i : Fin 4) :
    ballEval scale (inputBalls k) (coefficientExpr i) = some (coefficientBalls k i) := by
  fin_cases k <;> fin_cases i
  · exact checked0_0
  · exact checked0_1
  · exact checked0_2
  · exact checked0_3
  · exact checked1_0
  · exact checked1_1
  · exact checked1_2
  · exact checked1_3
  · exact checked2_0
  · exact checked2_1
  · exact checked2_2
  · exact checked2_3

theorem input_contains (t : NodeParameter) (k : Fin 3) :
    ∀ j, (inputBalls k j).Contains scale
      (physicalValues (familyData t).v (branchRoot t (rankIndex k)) j : ℂ) := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have ht := branchRoot_narrow_bracket t k
    rw [real_contains_iff _ _ (by fin_cases k <;> rfl)]
    fin_cases k <;>
      norm_num [inputBalls,input0,input1,input2,scale,physicalValues,rankLower,rankUpper,rankIndex] at ht ⊢
    all_goals apply abs_le.mpr; constructor <;> linarith
  · rw [real_contains_iff _ _ (by fin_cases k <;> fin_cases i <;> rfl)]
    have hv := familyGeometry_deviation t i
    fin_cases k <;> fin_cases i <;>
      norm_num [inputBalls,input0,input1,input2,scale,physicalValues,
        geometryUnitCentreCoordinate,geometryUnitCentre,geometryUnitScale,
        geometryUnitWeight,geometryUnitDelta] at hv ⊢ <;> exact hv

theorem coefficient_contains (t : NodeParameter) (k : Fin 3) :
    ∀ i, (coefficientBalls k i).Contains scale
      (monicValues (familyData t).v (branchRoot t (rankIndex k)) i : ℂ) :=
  evalVector_sound rank_scale_pos _ _ (input_contains t k) coefficientExpr
    (coefficientBalls k) _ (fun i => coefficientExpr_meaning _ _ i
      (branchRoot_nopole t (rankIndex k)).1 (branchRoot_nopole t (rankIndex k)).2
      (branchRoot_ne_minus_one t (rankIndex k))) (coefficient_checked k)

noncomputable def sturmOfValues (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 0,z 1,quarticSturmD (z 0) (z 1) (z 2) (z 3),
    quarticSturmE (z 0) (z 1) (z 2) (z 3)]
noncomputable def sturmValues (v : Fin 4 → ℝ) (x : ℝ) : Fin 4 → ℝ :=
  sturmOfValues (monicValues v x)

theorem sturmVector_sound {S : ℕ} (hS : 0 < S) (a b : Fin 4 → FBall) (z : Fin 4 → ℝ)
    (hz : ∀ i, (a i).Contains S (z i : ℂ)) (h0 : b 0 = a 0) (h1 : b 1 = a 1)
    (hd : ballEval S a dExpr = some (b 2)) (he : ballEval S a eExpr = some (b 3)) :
    ∀ i, (b i).Contains S (sturmOfValues z i : ℂ) := by
  intro i
  fin_cases i
  · change (b 0).Contains S (z 0 : ℂ)
    rw [h0]
    exact hz 0
  · change (b 1).Contains S (z 1 : ℂ)
    rw [h1]
    exact hz 1
  · have hh := ballEval_real_sound hS a z hz dExpr hd
    rw [dExpr_meaning] at hh
    exact hh
  · have hh := ballEval_real_sound hS a z hz eExpr he
    rw [eExpr_meaning] at hh
    exact hh

theorem sturm_entries0 (k : Fin 3) : sturmBalls k 0 = coefficientBalls k 0 := rfl
theorem sturm_entries1 (k : Fin 3) : sturmBalls k 1 = coefficientBalls k 1 := rfl
theorem sturm_d_checked (k : Fin 3) :
    ballEval scale (coefficientBalls k) dExpr = some (sturmBalls k 2) := by
  fin_cases k
  · exact checked0_4
  · exact checked1_4
  · exact checked2_4
theorem sturm_e_checked (k : Fin 3) :
    ballEval scale (coefficientBalls k) eExpr = some (sturmBalls k 3) := by
  fin_cases k
  · exact checked0_5
  · exact checked1_5
  · exact checked2_5

theorem sturm_contains (t : NodeParameter) (k : Fin 3) :
    ∀ i, (sturmBalls k i).Contains scale
      (sturmValues (familyData t).v (branchRoot t (rankIndex k)) i : ℂ) :=
  sturmVector_sound rank_scale_pos (coefficientBalls k) (sturmBalls k)
    (monicValues (familyData t).v (branchRoot t (rankIndex k)))
    (coefficient_contains t k) (sturm_entries0 k) (sturm_entries1 k)
    (sturm_d_checked k) (sturm_e_checked k)

theorem monicValues_data (d : AlgebraicData CatalanCore.GNV.g239) (x : ℝ) :
    monicValues d.v x = ![monicB CatalanCore.GNV.g239 x,d.monicC x,d.monicD x,d.monicE x] := by
  funext i
  fin_cases i <;> rfl

theorem qExpr_rankQ (d : AlgebraicData CatalanCore.GNV.g239) (x : ℝ) :
    realEval (sturmValues d.v x) qExpr = GeometryCountsRanksProof.rankQ d x := by
  rw [qExpr_meaning]
  simp [sturmValues,sturmOfValues,monicValues_data,GeometryCountsRanksProof.rankQ]

theorem sExpr_rankS (d : AlgebraicData CatalanCore.GNV.g239) (x : ℝ) :
    realEval (sturmValues d.v x) sExpr = GeometryCountsRanksProof.rankS d x 1 := by
  rw [sExpr_meaning]
  simp [sturmValues,sturmOfValues,monicValues_data,GeometryCountsRanksProof.rankS]

theorem neg_sExpr_rankS (d : AlgebraicData CatalanCore.GNV.g239) (x : ℝ) :
    -realEval (sturmValues d.v x) sExpr = GeometryCountsRanksProof.rankS d x (-1) := by
  rw [sExpr_rankS]
  simp [GeometryCountsRanksProof.rankS]

theorem rank_q_positive (t : NodeParameter) (k : Fin 3) :
    0 < GeometryCountsRanksProof.rankQ (familyData t) (branchRoot t (rankIndex k)) := by
  have hq : ballEval scale (sturmBalls k) qExpr = some (qBalls k) := by
    fin_cases k
    · exact checked0_6
    · exact checked1_6
    · exact checked2_6
  have hp : 0 < (qBalls k).re-((qBalls k).rad : ℤ) := by
    fin_cases k
    · exact checked0_8.1
    · exact checked1_8.1
    · exact checked2_8.1
  have hh := ballEval_real_sound rank_scale_pos (sturmBalls k) _ (sturm_contains t k) qExpr hq
  rw [qExpr_rankQ] at hh
  exact real_pos_of_contains rank_scale_pos _ _ hh hp

theorem negative_eval_sound {n S : ℕ} (hS : 0 < S) (x : Fin n → FBall) (z : Fin n → ℝ)
    (hx : ∀ i, (x i).Contains S (z i : ℂ)) (e : Expr n) {b : FBall}
    (h : (ballEval S x e).map FBall.neg = some b) :
    b.Contains S ((-realEval z e : ℝ) : ℂ) := by
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
  rw [← he]
  simpa only [Complex.ofReal_neg] using FBall.neg_sound (ballEval_real_sound hS x z hx e ha)

theorem rank_s_positive (t : NodeParameter) (k : Fin 3) :
    0 < GeometryCountsRanksProof.rankS (familyData t) (branchRoot t (rankIndex k)) (rankSign k) := by
  have hc := sturm_contains t k
  fin_cases k
  · have hh := negative_eval_sound rank_scale_pos sturm0 _ hc sExpr checked0_7
    rw [neg_sExpr_rankS] at hh
    exact real_pos_of_contains rank_scale_pos rankS0 _ hh checked0_8.2
  · have hh := ballEval_real_sound rank_scale_pos sturm1 _ hc sExpr checked1_7
    rw [sExpr_rankS] at hh
    exact real_pos_of_contains rank_scale_pos rankS1 _ hh checked1_8.2
  · have hh := ballEval_real_sound rank_scale_pos sturm2 _ hc sExpr checked2_7
    rw [sExpr_rankS] at hh
    exact real_pos_of_contains rank_scale_pos rankS2 _ hh checked2_8.2

theorem family_rank_anchor_proof (t : NodeParameter) (i : Fin 3) :
    0 < GeometryCountsRanksProof.rankQ (familyData t) (branchRoot t (rankIndex i)) ∧
    0 < GeometryCountsRanksProof.rankS (familyData t) (branchRoot t (rankIndex i)) (rankSign i) :=
  ⟨rank_q_positive t i,rank_s_positive t i⟩
#print axioms family_rank_anchor_proof
end CatalanCore.Uniform.Root.G239.Curve.RankAnchors
