module

public import CatalanCore.Uniform.Content.Generic.UR.ArmFiniteCandidate
public import CatalanCore.Uniform.Content.Generic.UR.LownerFibreCopied
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaSolveSpecialize
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaRationalOps

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Copied

open Finset Matrix HOL

/-! Finite specialization and reindexing of the translated C13 candidate.
The lattice operations come from RowLownerRankLayers. Only the rational
fibre, its calibration, and its physical label equivalences enter here. -/

structure ArmFibreClass where
  rows : Finset ℕ
  columns : Finset ℕ
  block : Matrix rows columns ℚ
  level : ℕ → ℚ
  beforePole : ℕ → Prop
  /-- The block equals the rational block modulo p², which holds at reached order one. -/
  paired : Bool

noncomputable def armFibreEarlyRows (A : ArmFibreClass) (c : ℚ) :
    Finset A.rows := by
  classical
  exact if c = 0 then
    univ.filter (fun i : A.rows => A.beforePole i.val ∧ ∀ j, A.block i j = 0) else ∅

noncomputable def armFibreEarlyCols (A : ArmFibreClass) (c : ℚ) :
    Finset A.columns := by
  classical
  exact if c = 0 then
    univ.filter (fun j : A.columns => A.beforePole j.val ∧ ∀ i, A.block i j = 0) else ∅

theorem armFibreEarlyRows_mem {A : ArmFibreClass} {c : ℚ} {i : A.rows} :
    i ∈ armFibreEarlyRows A c ↔
      c = 0 ∧ A.beforePole i.val ∧ ∀ j, A.block i j = 0 := by
  classical
  by_cases hc : c = 0 <;> simp [armFibreEarlyRows,hc]

theorem armFibreEarlyCols_mem {A : ArmFibreClass} {c : ℚ}
    {j : A.columns} :
    j ∈ armFibreEarlyCols A c ↔
      c = 0 ∧ A.beforePole j.val ∧ ∀ i, A.block i j = 0 := by
  classical
  by_cases hc : c = 0 <;> simp [armFibreEarlyCols,hc]

theorem armFibreEarlyRows_card {A : ArmFibreClass} {c : ℚ}
    (he : ∀ j, A.beforePole j → j = 0) :
    (armFibreEarlyRows A c).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact Subtype.ext ((he _ (armFibreEarlyRows_mem.mp hi).2.1).trans
    (he _ (armFibreEarlyRows_mem.mp hj).2.1).symm)

theorem armFibreEarlyCols_card {A : ArmFibreClass} {c : ℚ}
    (he : ∀ j, A.beforePole j → j = 0) :
    (armFibreEarlyCols A c).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact Subtype.ext ((he _ (armFibreEarlyCols_mem.mp hi).2.1).trans
    (he _ (armFibreEarlyCols_mem.mp hj).2.1).symm)

noncomputable def armFibreRestrictedCount (A : ArmFibreClass) (c : ℚ) : ℕ := by
  classical
  let bC := lownerLambdaHeld A.block (A.level ∘ Subtype.val) c
  let bR := lownerLambdaHeld A.block.transpose (A.level ∘ Subtype.val) c
  let eC := (armFibreEarlyCols A c).card
  let eR := (armFibreEarlyRows A c).card
  exact if A.paired then bC + bR else bC + bR - min (min bC bR) (bC + bR - eC - eR)

theorem armFibreSafeCountMax (bC bR eC eR : ℕ) (he : eC + eR ≤ bC + bR) :
    bC + bR - min (min bC bR) (bC + bR - eC - eR) =
      max (max bC bR) (eC + eR) := by
  rcases le_total bC bR with hCR | hRC
  · rw [min_eq_left hCR, max_eq_right hCR]
    rcases le_total (eC + eR) bR with h | h
    · rw [min_eq_left (by omega : bC ≤ bC + bR - eC - eR), max_eq_left h]
      omega
    · rw [min_eq_right (by omega : bC + bR - eC - eR ≤ bC), max_eq_right h]
      omega
  · rw [min_eq_right hRC, max_eq_left hRC]
    rcases le_total (eC + eR) bC with h | h
    · rw [min_eq_left (by omega : bR ≤ bC + bR - eC - eR), max_eq_left h]
      omega
    · rw [min_eq_right (by omega : bC + bR - eC - eR ≤ bR), max_eq_right h]
      omega

/-- The layers of the counted candidate list: the first (unrestricted) layer, a
restricted layer at a finite level z, and the restricted layer at infinity
(the mass line ⟨1, 0⟩). -/
inductive ArmCountedLevel where
  | first
  | finite (z : ℚ)
  | infinity
  deriving DecidableEq

/-- The same block with every digit 1 and no early column: at level 0 the appended row is
the mass row, so the restricted count is the held count on the mass line. -/
def ArmFibreClass.atInfinity (A : ArmFibreClass) : ArmFibreClass :=
  { A with level := fun _ => 1, beforePole := fun _ => False }

/-- At infinity the early sets are empty, the digits are 1 and the level is 0:
the restricted count is the held count on the mass line of both sides, or of the larger side
when the block is only known modulo p. -/
theorem armFibreRestrictedCount_infinity (A : ArmFibreClass) :
    armFibreRestrictedCount A.atInfinity 0 =
      if A.paired then lownerLambdaHeld A.block (fun _ => (1 : ℚ)) 0 +
          lownerLambdaHeld A.block.transpose (fun _ => (1 : ℚ)) 0
        else max (lownerLambdaHeld A.block (fun _ => (1 : ℚ)) 0)
          (lownerLambdaHeld A.block.transpose (fun _ => (1 : ℚ)) 0) := by
  classical
  have hC : (armFibreEarlyCols A.atInfinity 0).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun j hj =>
      (armFibreEarlyCols_mem.mp hj).2.1)
  have hR : (armFibreEarlyRows A.atInfinity 0).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun j hj =>
      (armFibreEarlyRows_mem.mp hj).2.1)
  unfold armFibreRestrictedCount
  dsimp only
  rw [hC, hR]
  have hx : lownerLambdaHeld A.atInfinity.block (A.atInfinity.level ∘ Subtype.val) 0 =
      lownerLambdaHeld A.block (fun _ => (1 : ℚ)) 0 := rfl
  have hy : lownerLambdaHeld A.atInfinity.block.transpose (A.atInfinity.level ∘ Subtype.val) 0 =
      lownerLambdaHeld A.block.transpose (fun _ => (1 : ℚ)) 0 := rfl
  have hp : A.atInfinity.paired = A.paired := rfl
  rw [hx, hy, hp]
  split_ifs <;> omega

noncomputable def armFibreCandidateCount (A : ArmFibreClass)
    (level : ArmCountedLevel) : ℕ :=
  match level with
  | .first => Module.finrank ℚ A.block.mulVecLin.ker
  | .finite c => armFibreRestrictedCount A c
  | .infinity => armFibreRestrictedCount A.atInfinity 0

section EarlyPair

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R} {v : AddValuation K (WithTop ℤ)}
  {i j : Type*} [Fintype i] [Fintype j]

local notation "re" => IsLocalRing.residue R

/-- On the singleton early supports, only the early entry needs two digits
    of vanishing. Other entries in the same residue can contribute to the first block. -/
theorem armFibreEarlyPairVal
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ z : R, 0 ≤ v (algebraMap R K z))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (A : Matrix i j R) (i₀ : i) (j₀ : j) (y : i → R) (x : j → R)
    (hy : ∀ t, re ((A.transpose *ᵥ y) t) = 0)
    (hx : ∀ u, re ((A *ᵥ x) u) = 0)
    (hys : ∀ u, u ≠ i₀ → re (y u) = 0)
    (hxs : ∀ t, t ≠ j₀ → re (x t) = 0)
    (hA : (2 : WithTop ℤ) ≤ v (algebraMap R K (A i₀ j₀))) :
    (2 : WithTop ℤ) ≤ v (algebraMap R K (y ⬝ᵥ (A *ᵥ x))) := by
  classical
  let y₀ : i → R := fun u => if u = i₀ then y i₀ else 0
  let x₀ : j → R := fun t => if t = j₀ then x j₀ else 0
  have hry (u : i) : re (y₀ u) = re (y u) := by
    by_cases h : u = i₀
    · subst u
      simp [y₀]
    · simp [y₀, h, hys u h]
  have hrx (t : j) : re (x₀ t) = re (x t) := by
    by_cases h : t = j₀
    · subst t
      simp [x₀]
    · simp [x₀, h, hxs t h]
  have hy₀ : ∀ t, re ((A.transpose *ᵥ y₀) t) = 0 := by
    intro t
    simpa only [RingHom.map_mulVec, Function.comp_def, hry] using hy t
  have hdy (u : i) : re ((y - y₀) u) = 0 := by
    simp [hry u]
  have hdx (t : j) : re ((x - x₀) t) = 0 := by
    simp [hrx t]
  have h₁ := lownerLambda_zero_left_pair_val hϖ hP hvR hR A (y - y₀) x hdy hx
  have h₂ := lownerLambda_zero_left_pair_val hϖ hP hvR hR A.transpose (x - x₀) y₀ hdx hy₀
  rw [Matrix.dotProduct_transpose_mulVec] at h₂
  have h₀ : (2 : WithTop ℤ) ≤ v (algebraMap R K (y₀ ⬝ᵥ (A *ᵥ x₀))) := by
    have he : y₀ ⬝ᵥ (A *ᵥ x₀) = y i₀ * (A i₀ j₀ * x j₀) := by
      simp [dotProduct, Matrix.mulVec, y₀, x₀, mul_ite, ite_mul]
    rw [he, map_mul (algebraMap R K), map_mul (algebraMap R K),
      AddValuation.map_mul, AddValuation.map_mul]
    exact hA.trans ((le_add_of_nonneg_right (hvR (x j₀))).trans
      (le_add_of_nonneg_left (hvR (y i₀))))
  have he : y ⬝ᵥ (A *ᵥ x) =
      (y - y₀) ⬝ᵥ (A *ᵥ x) + (y₀ ⬝ᵥ (A *ᵥ (x - x₀)) + y₀ ⬝ᵥ (A *ᵥ x₀)) := by
    rw [← dotProduct_add, ← mulVec_add, sub_add_cancel, ← add_dotProduct, sub_add_cancel]
  rw [he, map_add (algebraMap R K), map_add (algebraMap R K)]
  exact (le_min h₁ ((le_min h₂ h₀).trans (v.map_add _ _))).trans (v.map_add _ _)

end EarlyPair

/-- A generalized inverse of a rational block. -/
theorem armFibreInverse_exists {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℚ) :
    ∃ G : Matrix n m ℚ, B * G * B = B := by
  classical
  let f := B.mulVecLin
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := LinearMap.exists_extend s
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  let y : f.range := ⟨B *ᵥ x, x, rfl⟩
  have h1 : g (B *ᵥ x) = s y := LinearMap.congr_fun hg y
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hs y)
  rw [h1]
  exact h2

noncomputable def armFibreInverse {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℚ) :
    Matrix n m ℚ :=
  Classical.choose (armFibreInverse_exists B)

theorem armFibreInverse_spec {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℚ) :
    B * armFibreInverse B * B = B :=
  Classical.choose_spec (armFibreInverse_exists B)

section SecondPair

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R} {v : AddValuation K (WithTop ℤ)}
  {i j : Type*} [Fintype i] [Fintype j]

local notation "re" => IsLocalRing.residue R

private theorem armDot_val {n : Type*} [Fintype n] (u w : n → K) (c e : WithTop ℤ)
    (hu : ∀ a, c ≤ v (u a)) (hw : ∀ a, e ≤ v (w a)) : c + e ≤ v (u ⬝ᵥ w) := by
  unfold dotProduct
  apply AddValuation.map_le_sum
  intro a _
  rw [AddValuation.map_mul]
  exact add_le_add (hu a) (hw a)

/-- A block equal to its rational block modulo p² pairs every two lifted first kernel vectors
to second order. -/
theorem armFibreSecondPairVal
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ z : R, 0 ≤ v (algebraMap R K z))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (T : Matrix i j R) (B : Matrix i j ℚ)
    (hT : ∀ a b, (2 : WithTop ℤ) ≤ v (algebraMap R K (T a b) - (B a b : K)))
    (hG : ∀ a b, 0 ≤ v ((armFibreInverse B a b : ℚ) : K))
    (y : i → R) (x : j → R)
    (hy : ∀ t, re ((T.transpose *ᵥ y) t) = 0)
    (hx : ∀ u, re ((T *ᵥ x) u) = 0) :
    (2 : WithTop ℤ) ≤ v (algebraMap R K (y ⬝ᵥ (T *ᵥ x))) := by
  classical
  let t : Matrix i j K := T.map (algebraMap R K)
  let b : Matrix i j K := B.map (Rat.castHom K)
  let g : Matrix j i K := (armFibreInverse B).map (Rat.castHom K)
  let Y : i → K := algebraMap R K ∘ y
  let X : j → K := algebraMap R K ∘ x
  have hz (a : R) (ha : re a = 0) : 1 ≤ v (algebraMap R K a) :=
    lownerResidue_zero_val hR hϖ hP hvR (hvR a)
      ((lownerResidue_algebraMap hR a (hvR a)).trans ha)
  have hbg : b * g * b = b := by
    simp only [b, g, ← Matrix.map_mul, armFibreInverse_spec]
  have h12 : (1 : WithTop ℤ) ≤ 2 := by decide
  have hrow (a : i) : 1 ≤ v ((b *ᵥ X) a) := by
    have h1 : 1 ≤ v ((t *ᵥ X) a) := by
      have h := hz _ (hx a)
      rwa [RingHom.map_mulVec] at h
    have h2 : 2 ≤ v (((t - b) *ᵥ X) a) := by
      have h := armDot_val (v := v) (fun c => (t - b) a c) X 2 0 (hT a) (fun c => hvR (x c))
      rwa [add_zero] at h
    have he : (b *ᵥ X) a = (t *ᵥ X) a - ((t - b) *ᵥ X) a := by
      rw [Matrix.sub_mulVec, Pi.sub_apply, sub_sub_cancel]
    rw [he]
    exact v.map_le_sub h1 (h12.trans h2)
  have hcol (c : j) : 1 ≤ v ((Y ᵥ* b) c) := by
    have h1 : 1 ≤ v ((Y ᵥ* t) c) := by
      have h := hz _ (hy c)
      rw [RingHom.map_mulVec, Matrix.transpose_map, Matrix.mulVec_transpose] at h
      exact h
    have h2 : 2 ≤ v ((Y ᵥ* (t - b)) c) := by
      have h := armDot_val (v := v) Y (fun a => (t - b) a c) 0 2 (fun a => hvR (y a))
        (fun a => hT a c)
      rwa [zero_add] at h
    have he : (Y ᵥ* b) c = (Y ᵥ* t) c - (Y ᵥ* (t - b)) c := by
      rw [Matrix.vecMul_sub, Pi.sub_apply, sub_sub_cancel]
    rw [he]
    exact v.map_le_sub h1 (h12.trans h2)
  have hmain : algebraMap R K (y ⬝ᵥ (T *ᵥ x)) =
      Y ⬝ᵥ ((t - b) *ᵥ X) + (Y ᵥ* b) ⬝ᵥ (g *ᵥ (b *ᵥ X)) := by
    have h0 : algebraMap R K (y ⬝ᵥ (T *ᵥ x)) = Y ⬝ᵥ (t *ᵥ X) := by
      rw [RingHom.map_dotProduct]
      congr 1
      funext a
      exact RingHom.map_mulVec _ _ _ _
    have h1 : (Y ᵥ* b) ⬝ᵥ (g *ᵥ (b *ᵥ X)) = Y ⬝ᵥ (b *ᵥ X) := by
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hbg]
    rw [h0, h1, Matrix.sub_mulVec, dotProduct_sub, sub_add_cancel]
  rw [hmain]
  have h1 : 2 ≤ v (Y ⬝ᵥ ((t - b) *ᵥ X)) := by
    have h := armDot_val (v := v) Y ((t - b) *ᵥ X) 0 2 (fun a => hvR (y a)) (fun a => by
      have h := armDot_val (v := v) (fun c => (t - b) a c) X 2 0 (hT a) (fun c => hvR (x c))
      rwa [add_zero] at h)
    rwa [zero_add] at h
  have h2 : 2 ≤ v ((Y ᵥ* b) ⬝ᵥ (g *ᵥ (b *ᵥ X))) := by
    have h := armDot_val (v := v) (Y ᵥ* b) (g *ᵥ (b *ᵥ X)) 1 1 hcol (fun c => by
      have h := armDot_val (v := v) (fun a => g c a) (b *ᵥ X) 0 1 (fun a => hG c a) hrow
      rwa [zero_add] at h)
    exact (show (1 : WithTop ℤ) + 1 = 2 by norm_num) ▸ h
  exact (le_min h1 h2).trans (v.map_add _ _)

end SecondPair

section CompiledRectangle

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

local notation "k" => IsLocalRing.ResidueField R
local notation "P" => algebraMap R K ϖ
local notation "re" => IsLocalRing.residue R

/-- At a finite rational level, an augmented rank specializes both the
held count and the common mass and moment equation. -/
theorem armFibreHeldSpecializes {u w : Type*} [Fintype u] [Fintype w] {p : ℕ}
    [CharP k p] (hpv : PAdicVal v p) (hϖ : Irreducible ϖ) (hP : v P = 1)
    (hvR : ∀ z : R, 0 ≤ v (algebraMap R K z))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (B : Matrix u w ℚ) (V : w → ℚ) (z : ℚ)
    (hlarge : letI := Classical.decEq u; letI := Classical.decEq w
      lownerLambda_rectangularRank_height (lownerLambda_appendRow B (fun i => V i - z)) < p)
    (hz : ¬ p ∣ z.den) (hV : ∀ i, ¬ p ∣ (V i).den)
    (hsub : ∀ i, ¬ p ∣ (V i - z).den) :
    let ℓ : LownerLambdaMomentLine k := ⟨-lownerQDigit k z, 1, Or.inr one_ne_zero⟩
    ∃ W : Submodule k (w → k), W ≤ (B.map (lownerQDigit k)).mulVecLin.ker ∧
      Module.finrank k W = lownerLambdaHeld B V z ∧
      (∀ x ∈ W, ℓ.Holds (∑ i, x i) (∑ i, lownerQDigit k (V i) * x i)) ∧
      (∀ x, x ∈ W ↔ (B.map (lownerQDigit k)) *ᵥ x = 0 ∧
        ℓ.Holds (∑ i, x i) (∑ i, lownerQDigit k (V i) * x i)) := by
  classical
  dsimp only
  let L := lownerQDigit k
  let C := lownerLambda_appendRow (B.map L) (fun i => L (V i) - L z)
  have hC : C = (lownerLambda_appendRow B (fun i => V i - z)).map L := by
    ext i j
    cases i with
    | inl i => rfl
    | inr i =>
      exact (lownerLambda_specialize_sub hpv hϖ hP hvR hR _ _ (hV j) hz (hsub j)).symm
  have hs := lownerLambda_rectangularRank_specializes hpv hϖ hP hvR hR _ hlarge
  have hCr : C.rank = (lownerLambda_appendRow B (fun i => V i - z)).rank := by
    rw [hC]
    exact hs
  let ℓ : LownerLambdaMomentLine k := ⟨-L z, 1, Or.inr one_ne_zero⟩
  have hline (x : w → k) : (∑ i, (L (V i) - L z) * x i) = 0 ↔
      ℓ.Holds (∑ i, x i) (∑ i, L (V i) * x i) := by
    change (∑ i, (L (V i) - L z) * x i) = 0 ↔
      -L z * (∑ i, x i) + 1 * (∑ i, L (V i) * x i) = 0
    rw [one_mul, neg_mul, add_comm, ← sub_eq_add_neg]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hker (x : w → k) : x ∈ C.mulVecLin.ker ↔ (B.map L) *ᵥ x = 0 ∧
      ℓ.Holds (∑ i, x i) (∑ i, L (V i) * x i) := by
    rw [LinearMap.mem_ker]
    change C *ᵥ x = 0 ↔ _
    unfold C
    rw [lownerLambda_appendRow_mulVec_zero, hline]
  refine ⟨C.mulVecLin.ker, fun x hx => ((hker x).mp hx).1, ?_,
    fun x hx => ((hker x).mp hx).2, hker⟩
  rw [lownerLambda_held_eq_rank]
  have hdim := C.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, hCr] at hdim
  omega

end CompiledRectangle

private theorem armFibreSupportedAxis {k ι : Type*} [Field k] [Fintype ι]
    [DecidableEq ι] (U : Submodule k (ι → k)) (i : ι) (hi : Pi.single i 1 ∈ U) :
    ∃ E : Submodule k (ι → k), E ≤ U ∧ Module.finrank k E = 1 ∧
      ∀ x ∈ E, ∀ j ≠ i, x j = 0 := by
  let v : ι → k := Pi.single i 1
  let E : Submodule k (ι → k) := Submodule.span k {v}
  have hv : v ≠ 0 := by
    intro he
    have h := congrFun he i
    simp [v] at h
  refine ⟨E, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hi),
    finrank_span_singleton hv, ?_⟩
  intro x hx j hj
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
  simp [v, Pi.single_eq_of_ne hj]

section SafeChoice

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R} {v : AddValuation K (WithTop ℤ)}
  {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

local notation "k" => IsLocalRing.ResidueField R
local notation "P" => algebraMap R K ϖ
local notation "re" => IsLocalRing.residue R

/-- Choose one complete held side, or both early axes when their combined
dimension is larger. The retained spaces have an actual integral pairing. -/
theorem armFibreSafeLocalChoice (hϖ : Irreducible ϖ) (hP : v P = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ x : K, 0 ≤ v x → ∃ a : R, algebraMap R K a = x)
    (A : Matrix i j R) (Y : Submodule k (i → k)) (X : Submodule k (j → k))
    (hY : Y ≤ (A.map re).transpose.mulVecLin.ker)
    (hX : X ≤ (A.map re).mulVecLin.ker)
    (e : ℕ) (hE : e ≤ 2)
    (hearly : max (Module.finrank k Y) (Module.finrank k X) < e →
      ∃ i₀ j₀, Pi.single i₀ 1 ∈ Y ∧ Pi.single j₀ 1 ∈ X ∧
        (2 : WithTop ℤ) ≤ v (algebraMap R K (A i₀ j₀))) :
    ∃ (U : Submodule k (i → k)) (V : Submodule k (j → k)), U ≤ Y ∧ V ≤ X ∧
      max (max (Module.finrank k Y) (Module.finrank k X)) e ≤
        Module.finrank k U + Module.finrank k V ∧
      ∀ y x, re ∘ y ∈ U → re ∘ x ∈ V →
        (2 : WithTop ℤ) ≤ v (algebraMap R K (y ⬝ᵥ (A *ᵥ x))) := by
  have hy0 (y : i → R) (hy : re ∘ y ∈ Y) (t : j) : re ((A.transpose *ᵥ y) t) = 0 := by
    rw [RingHom.map_mulVec]
    exact congrFun (LinearMap.mem_ker.mp (hY hy)) t
  have hx0 (x : j → R) (hx : re ∘ x ∈ X) (t : i) : re ((A *ᵥ x) t) = 0 := by
    rw [RingHom.map_mulVec]
    exact congrFun (LinearMap.mem_ker.mp (hX hx)) t
  by_cases h : max (Module.finrank k Y) (Module.finrank k X) < e
  · obtain ⟨i₀,j₀,hi,hj,hpair⟩ := hearly h
    obtain ⟨U,hU,hUd,hUs⟩ := armFibreSupportedAxis Y i₀ hi
    obtain ⟨V,hV,hVd,hVs⟩ := armFibreSupportedAxis X j₀ hj
    refine ⟨U,V,hU,hV,?_,fun y x hy hx => ?_⟩
    · rw [hUd, hVd, max_eq_right h.le]
      exact hE
    · exact armFibreEarlyPairVal hϖ hP hvR hR A i₀ j₀ y x
        (hy0 y (hU hy)) (hx0 x (hV hx)) (hUs _ hy) (hVs _ hx) hpair
  · have h' := le_of_not_gt h
    rcases le_total (Module.finrank k Y) (Module.finrank k X) with hYX | hXY
    · refine ⟨⊥,X,bot_le,le_rfl,?_,fun y x hy hx => ?_⟩
      · rw [max_eq_left h', max_eq_right hYX, finrank_bot, zero_add]
      · have hy' : re ∘ y = 0 := by simpa using hy
        exact lownerLambda_zero_left_pair_val hϖ hP hvR hR A y x
          (fun t => congrFun hy' t) (hx0 x hx)
    · refine ⟨Y,⊥,le_rfl,bot_le,?_,fun y x hy hx => ?_⟩
      · rw [max_eq_left h', max_eq_left hXY, finrank_bot, add_zero]
      · have hx' : re ∘ x = 0 := by simpa using hx
        have hp := lownerLambda_zero_left_pair_val hϖ hP hvR hR A.transpose x y
          (fun t => congrFun hx' t) (hy0 y hy)
        rwa [Matrix.dotProduct_transpose_mulVec] at hp

end SafeChoice

section ClassNullity

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

local notation "k" => IsLocalRing.ResidueField R
local notation "P" => algebraMap R K ϖ

/-- A finite rational block and its physical reindexing have the same
first nullity once the fixed rank height is past. -/
theorem armFibreClassNullity {i j i' j' : Type*}
    [Fintype i] [Fintype j] [Fintype i'] [Fintype j'] {p : ℕ}
    [CharP k p] (hpv : PAdicVal v p) (hϖ : Irreducible ϖ) (hP : v P = 1)
    (hvR : ∀ z : R, 0 ≤ v (algebraMap R K z))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (B : Matrix i j ℚ) (A : Matrix i' j' k)
    (er : i ≃ i') (ec : j ≃ j')
    (hA : ∀ a b, A (er a) (ec b) = lownerQDigit k (B a b))
    (hlarge : letI := Classical.decEq i; letI := Classical.decEq j
      lownerLambda_rectangularRank_height B < p) :
    Module.finrank k A.mulVecLin.ker = Module.finrank ℚ B.mulVecLin.ker := by
  classical
  have hM : Matrix.reindex er.symm ec.symm A = B.map (lownerQDigit k) := by
    ext a b
    exact hA a b
  have hr := Matrix.rank_reindex er.symm ec.symm A
  rw [hM, lownerLambda_rectangularRank_specializes hpv hϖ hP hvR hR B hlarge] at hr
  have hA' := A.mulVecLin.finrank_range_add_finrank_ker
  have hB' := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, ← hr,
    ← Fintype.card_congr ec] at hA'
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hB'
  omega

end ClassNullity

section RestrictedClass

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)} {p : ℕ}

local notation "k" => IsLocalRing.ResidueField R
local notation "P" => algebraMap R K ϖ
local notation "re" => IsLocalRing.residue R

/-- Realize the rational restricted count on one physical fibre. The
early masks indicate which lifted corner must vanish to second order. -/
theorem armFibreRestrictedClass [CharP k p]
    (hpv : PAdicVal v p) (hϖ : Irreducible ϖ) (hP : v P = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ x : K, 0 ≤ v x → ∃ a : R, algebraMap R K a = x)
    (A : ArmFibreClass) (z : ℚ) (T : Matrix A.rows A.columns R)
    (hT : T.map re = A.block.map (lownerQDigit k))
    (hpos : ∀ i, A.beforePole i → i = 0)
    (hzero : ∀ i, A.beforePole i → A.level i = 0)
    (hRheight : letI := Classical.decEq A.columns; letI := Classical.decEq A.rows
      lownerLambda_rectangularRank_height (lownerLambda_appendRow A.block.transpose
        (fun i : A.rows => A.level i.val - z)) < p)
    (hCheight : letI := Classical.decEq A.rows; letI := Classical.decEq A.columns
      lownerLambda_rectangularRank_height (lownerLambda_appendRow A.block
        (fun i : A.columns => A.level i.val - z)) < p)
    (hz : ¬ p ∣ z.den) (hV : ∀ i ∈ A.rows ∪ A.columns, ¬ p ∣ (A.level i).den)
    (hsub : ∀ i ∈ A.rows ∪ A.columns, ¬ p ∣ (A.level i - z).den)
    (hEarly : ∀ i ∈ armFibreEarlyRows A z, ∀ j ∈ armFibreEarlyCols A z,
      (2 : WithTop ℤ) ≤ v (algebraMap R K (T i j)))
    (hSecond : A.paired = true →
      (∀ i j, (2 : WithTop ℤ) ≤ v (algebraMap R K (T i j) - (A.block i j : K))) ∧
      ∀ i j, 0 ≤ v ((armFibreInverse A.block i j : ℚ) : K)) :
    let ℓ : LownerLambdaMomentLine k := ⟨-lownerQDigit k z, 1, Or.inr one_ne_zero⟩
    ∃ U : Submodule k (A.rows → k), ∃ V : Submodule k (A.columns → k),
      U ≤ (T.map re).transpose.mulVecLin.ker ∧ V ≤ (T.map re).mulVecLin.ker ∧
      armFibreRestrictedCount A z ≤ Module.finrank k U + Module.finrank k V ∧
      (∀ x ∈ U, ℓ.Holds (∑ i, x i) (∑ i, lownerQDigit k (A.level i.val) * x i)) ∧
      (∀ x ∈ V, ℓ.Holds (∑ i, x i) (∑ i, lownerQDigit k (A.level i.val) * x i)) ∧
      (∀ y x, re ∘ y ∈ U → re ∘ x ∈ V →
        (2 : WithTop ℤ) ≤ v (algebraMap R K (y ⬝ᵥ (T *ᵥ x)))) := by
  classical
  dsimp only
  let E := armFibreEarlyRows A z
  let G := armFibreEarlyCols A z
  obtain ⟨Y,hY,hdY,hLY,hYS⟩ := armFibreHeldSpecializes hpv hϖ hP hvR hR
    A.block.transpose (A.level ∘ Subtype.val) z hRheight hz
      (fun i => hV _ (Finset.mem_union_left _ i.property))
      (fun i => hsub _ (Finset.mem_union_left _ i.property))
  obtain ⟨X,hX,hdX,hLX,hXS⟩ := armFibreHeldSpecializes hpv hϖ hP hvR hR
    A.block (A.level ∘ Subtype.val) z hCheight hz
      (fun i => hV _ (Finset.mem_union_right _ i.property))
      (fun i => hsub _ (Finset.mem_union_right _ i.property))
  have hY' : Y ≤ (T.map re).transpose.mulVecLin.ker := by
    rw [hT]
    exact hY
  have hX' : X ≤ (T.map re).mulVecLin.ker := by
    rw [hT]
    exact hX
  by_cases hPaired : A.paired = true
  · refine ⟨Y, X, hY', hX', ?_, hLY, hLX, fun y x hy hx => ?_⟩
    · unfold armFibreRestrictedCount
      dsimp only
      rw [if_pos hPaired, ← hdX, ← hdY]
      exact (Nat.add_comm _ _).le
    · refine armFibreSecondPairVal hϖ hP hvR hR T A.block (hSecond hPaired).1 (hSecond hPaired).2
        y x (fun t => ?_) (fun u => ?_)
      · rw [RingHom.map_mulVec]
        exact congrFun (LinearMap.mem_ker.mp (hY' hy)) t
      · rw [RingHom.map_mulVec]
        exact congrFun (LinearMap.mem_ker.mp (hX' hx)) u
  have hEi (i : A.rows) (hi : i ∈ E) : Pi.single i 1 ∈ Y := by
    obtain ⟨hz0,hi',hrow⟩ := armFibreEarlyRows_mem.mp hi
    apply (hYS _).mpr
    constructor
    · ext j
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, hrow, lownerQDigit]
    · simp [LownerLambdaMomentLine.Holds, hz0, hzero _ hi', Pi.single_apply, mul_ite, lownerQDigit]
  have hGi (j : A.columns) (hj : j ∈ G) : Pi.single j 1 ∈ X := by
    obtain ⟨hz0,hj',hcol⟩ := armFibreEarlyCols_mem.mp hj
    apply (hXS _).mpr
    constructor
    · ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, hcol, lownerQDigit]
    · simp [LownerLambdaMomentLine.Holds, hz0, hzero _ hj', Pi.single_apply, mul_ite, lownerQDigit]
  have hE : E.card ≤ 1 := armFibreEarlyRows_card hpos
  have hG : G.card ≤ 1 := armFibreEarlyCols_card hpos
  have hEd : E.card ≤ Module.finrank k Y := by
    by_cases h : E.Nonempty
    · obtain ⟨i,hi⟩ := h
      obtain ⟨W,hW,hdW,_⟩ := armFibreSupportedAxis Y i (hEi i hi)
      have hdim := Submodule.finrank_mono hW
      rw [hdW] at hdim
      exact hE.trans hdim
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      exact Nat.zero_le _
  have hGd : G.card ≤ Module.finrank k X := by
    by_cases h : G.Nonempty
    · obtain ⟨j,hj⟩ := h
      obtain ⟨W,hW,hdW,_⟩ := armFibreSupportedAxis X j (hGi j hj)
      have hdim := Submodule.finrank_mono hW
      rw [hdW] at hdim
      exact hG.trans hdim
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      exact Nat.zero_le _
  obtain ⟨U,V,hUY,hVX,hd,hpair⟩ :=
    armFibreSafeLocalChoice hϖ hP hvR hR T Y X hY' hX' (G.card + E.card)
      (by omega) (fun hm => by
        have hltY := (le_max_left _ _).trans_lt hm
        have hltX := (le_max_right _ _).trans_lt hm
        obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
        obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < G.card by omega)
        exact ⟨i,j,hEi i hi,hGi j hj,hEarly i hi j hj⟩)
  refine ⟨U,V,hUY.trans hY',hVX.trans hX',?_,
    fun x hx => hLY x (hUY hx), fun x hx => hLX x (hVX hx),hpair⟩
  have he : G.card + E.card ≤ Module.finrank k X + Module.finrank k Y := Nat.add_le_add hGd hEd
  have hcount :
      armFibreRestrictedCount A z =
        max (max (Module.finrank k Y) (Module.finrank k X)) (G.card + E.card) := by
    rw [max_comm (Module.finrank k Y) (Module.finrank k X)]
    change armFibreRestrictedCount A z = _
    unfold armFibreRestrictedCount
    dsimp only
    rw [if_neg hPaired, ← hdX, ← hdY]
    change Module.finrank k X + Module.finrank k Y -
      min (min (Module.finrank k X) (Module.finrank k Y))
      (Module.finrank k X + Module.finrank k Y - G.card - E.card) = _
    exact armFibreSafeCountMax _ _ _ _ he
  rw [hcount]
  exact hd

end RestrictedClass

private theorem armFibreReindexedKernel {k i j i' j' : Type*}
    [Field k] [Fintype i] [Fintype j] [Fintype i'] [Fintype j']
    (er : i ≃ i') (ec : j ≃ j') (A : Matrix i' j' k)
    (X : Submodule k (j → k)) (hX : X ≤ (A.submatrix er ec).mulVecLin.ker) :
    X.map (LinearEquiv.funCongrLeft k k ec.symm).toLinearMap ≤ A.mulVecLin.ker := by
  rintro x ⟨x₀,hx₀,rfl⟩
  have h := LinearMap.mem_ker.mp (hX hx₀)
  apply LinearMap.mem_ker.mpr
  funext i₀
  obtain ⟨a,rfl⟩ := er.surjective i₀
  change (∑ j₀, A (er a) j₀ * (LinearEquiv.funCongrLeft k k ec.symm) x₀ j₀) = 0
  rw [← ec.sum_comp (fun b => A (er a) b * (LinearEquiv.funCongrLeft k k ec.symm) x₀ b)]
  simpa [LinearEquiv.funCongrLeft_apply,Matrix.mulVec,dotProduct] using congrFun h a

section ReindexedPair

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {v : AddValuation K (WithTop ℤ)}
  {i j i' j' : Type*} [Fintype i] [Fintype j] [Fintype i'] [Fintype j']

local notation "k" => IsLocalRing.ResidueField R
local notation "re" => IsLocalRing.residue R

/-- Transport both held spaces and the second-order pairing on lifts
through the exact finite row and column label equivalences. -/
theorem armFibreReindexedPairing
    (er : i ≃ i') (ec : j ≃ j') (T : Matrix i' j' R)
    (vr : i' → k) (vc : j' → k) (ℓ : LownerLambdaMomentLine k)
    (Y : Submodule k (i → k)) (X : Submodule k (j → k))
    (hY : Y ≤ ((T.submatrix er ec).map re).transpose.mulVecLin.ker)
    (hX : X ≤ ((T.submatrix er ec).map re).mulVecLin.ker)
    (hLY : ∀ y ∈ Y, ℓ.Holds (∑ i, y i) (∑ i, vr (er i) * y i))
    (hLX : ∀ x ∈ X, ℓ.Holds (∑ j, x j) (∑ j, vc (ec j) * x j))
    (hsame : ∀ y x, re ∘ y ∈ Y → re ∘ x ∈ X →
      (2 : WithTop ℤ) ≤ v (algebraMap R K (y ⬝ᵥ ((T.submatrix er ec) *ᵥ x)))) :
    ∃ (U : Submodule k (i' → k)) (V : Submodule k (j' → k)),
      U ≤ (T.map re).transpose.mulVecLin.ker ∧ V ≤ (T.map re).mulVecLin.ker ∧
      Module.finrank k U = Module.finrank k Y ∧ Module.finrank k V = Module.finrank k X ∧
      (∀ y ∈ U, ℓ.Holds (∑ i, y i) (∑ i, vr i * y i)) ∧
      (∀ x ∈ V, ℓ.Holds (∑ j, x j) (∑ j, vc j * x j)) ∧
      (∀ y x, re ∘ y ∈ U → re ∘ x ∈ V →
        (2 : WithTop ℤ) ≤ v (algebraMap R K (y ⬝ᵥ (T *ᵥ x)))) := by
  let E := LinearEquiv.funCongrLeft k k er.symm
  let G := LinearEquiv.funCongrLeft k k ec.symm
  let U := Y.map E.toLinearMap
  let V := X.map G.toLinearMap
  have he (y : i → k) (a : i) : E y (er a) = y a := by simp [E,LinearEquiv.funCongrLeft_apply]
  have hg (x : j → k) (b : j) : G x (ec b) = x b := by simp [G,LinearEquiv.funCongrLeft_apply]
  refine ⟨U,V,armFibreReindexedKernel ec er (T.map re).transpose _ hY,
    armFibreReindexedKernel er ec (T.map re) _ hX,
    E.finrank_map_eq Y,G.finrank_map_eq X,?_,?_,?_⟩
  · rintro y ⟨a,ha,rfl⟩
    change ℓ.Holds (∑ i, E a i) (∑ i, vr i * E a i)
    rw [← er.sum_comp (E a), ← er.sum_comp (fun i => vr i * E a i)]
    simpa only [Function.comp_apply,he] using hLY a ha
  · rintro x ⟨b,hb,rfl⟩
    change ℓ.Holds (∑ j, G b j) (∑ j, vc j * G b j)
    rw [← ec.sum_comp (G b), ← ec.sum_comp (fun j => vc j * G b j)]
    simpa only [Function.comp_apply,hg] using hLX b hb
  · intro y x hy hx
    obtain ⟨a,ha,hay⟩ := hy
    obtain ⟨b,hb,hbx⟩ := hx
    have hyr : re ∘ (y ∘ er) = a := by
      funext i
      have h := (congrFun hay (er i)).symm
      change re (y (er i)) = E a (er i) at h
      exact h.trans (he a i)
    have hxr : re ∘ (x ∘ ec) = b := by
      funext j
      have h := (congrFun hbx (ec j)).symm
      change re (x (ec j)) = G b (ec j) at h
      exact h.trans (hg b j)
    have hpair := hsame (y ∘ er) (x ∘ ec) (hyr.symm ▸ ha) (hxr.symm ▸ hb)
    have h : (y ∘ er) ⬝ᵥ ((T.submatrix er ec) *ᵥ (x ∘ ec)) = y ⬝ᵥ (T *ᵥ x) := by
      change (∑ a : i, y (er a) * ∑ b : j, T (er a) (ec b) * x (ec b)) =
        ∑ a : i', y a * ∑ b : j', T a b * x b
      rw [← er.sum_comp (fun a => y a * ∑ b, T a b * x b)]
      apply Finset.sum_congr rfl
      intro a _
      exact congrArg (fun s => y (er a) * s) (ec.sum_comp (fun b => T (er a) b * x b))
    rwa [h] at hpair

end ReindexedPair


section PhysicalFibre

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)} {p : ℕ}
  {i j : Type*} [Fintype i] [Fintype j]

local notation "k" => IsLocalRing.ResidueField R
local notation "P" => algebraMap R K ϖ
local notation "re" => IsLocalRing.residue R

/-- The data to transfer from one actual residue fibre. The geometry
and the two normalized digit comparisons determine its entries. -/
structure ArmPhysicalFibreRead (v : AddValuation K (WithTop ℤ)) (T : Matrix i j R)
    (vr : i → k) (vc : j → k) (A : ArmFibreClass) where
  rows : A.rows ≃ i
  columns : A.columns ≃ j
  block : ∀ a b, re (T (rows a) (columns b)) = lownerQDigit k (A.block a b)
  rowDigit : ∀ a, vr (rows a) = lownerQDigit k (A.level a.val)
  columnDigit : ∀ b, vc (columns b) = lownerQDigit k (A.level b.val)
  early : ∀ a b, A.beforePole a.val → A.beforePole b.val →
    (2 : WithTop ℤ) ≤ v (algebraMap R K (T (rows a) (columns b)))
  second : A.paired = true → ∀ a b,
    (2 : WithTop ℤ) ≤ v (algebraMap R K (T (rows a) (columns b)) - (A.block a b : K))

theorem armFibreActualRestrictedClass [CharP k p]
    (hpv : PAdicVal v p) (hϖ : Irreducible ϖ) (hP : v P = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ x : K, 0 ≤ v x → ∃ a : R, algebraMap R K a = x)
    (A : ArmFibreClass) (z : ℚ) (T : Matrix i j R) (vr : i → k) (vc : j → k)
    (D : ArmPhysicalFibreRead v T vr vc A)
    (hpos : ∀ i, A.beforePole i → i = 0)
    (hzero : ∀ i, A.beforePole i → A.level i = 0)
    (hRheight : letI := Classical.decEq A.columns; letI := Classical.decEq A.rows
      lownerLambda_rectangularRank_height (lownerLambda_appendRow A.block.transpose
        (fun i : A.rows => A.level i.val - z)) < p)
    (hCheight : letI := Classical.decEq A.rows; letI := Classical.decEq A.columns
      lownerLambda_rectangularRank_height (lownerLambda_appendRow A.block
        (fun i : A.columns => A.level i.val - z)) < p)
    (hz : ¬ p ∣ z.den) (hV : ∀ i ∈ A.rows ∪ A.columns, ¬ p ∣ (A.level i).den)
    (hsub : ∀ i ∈ A.rows ∪ A.columns, ¬ p ∣ (A.level i - z).den)
    (hInv : ∀ i j, ¬ p ∣ (armFibreInverse A.block i j).den) :
    let ℓ : LownerLambdaMomentLine k := ⟨-lownerQDigit k z, 1, Or.inr one_ne_zero⟩
    ∃ U : Submodule k (i → k), ∃ V : Submodule k (j → k),
      U ≤ (T.map re).transpose.mulVecLin.ker ∧ V ≤ (T.map re).mulVecLin.ker ∧
      armFibreRestrictedCount A z ≤ Module.finrank k U + Module.finrank k V ∧
      (∀ x ∈ U, ℓ.Holds (∑ i, x i) (∑ i, vr i * x i)) ∧
      (∀ x ∈ V, ℓ.Holds (∑ i, x i) (∑ i, vc i * x i)) ∧
      (∀ y x, re ∘ y ∈ U → re ∘ x ∈ V →
        (2 : WithTop ℤ) ≤ v (algebraMap R K (y ⬝ᵥ (T *ᵥ x)))) := by
  classical
  dsimp only
  let T₀ := T.submatrix D.rows D.columns
  let ℓ : LownerLambdaMomentLine k := ⟨-lownerQDigit k z, 1, Or.inr one_ne_zero⟩
  have hT : T₀.map re = A.block.map (lownerQDigit k) := by ext a b; exact D.block a b
  obtain ⟨Y,X,hY,hX,hd,hLY,hLX,hP'⟩ :=
    armFibreRestrictedClass hpv hϖ hP hvR hR A z T₀ hT hpos hzero
      hRheight hCheight hz hV hsub
      (fun a ha b hb => D.early a b
        (armFibreEarlyRows_mem.mp ha).2.1 (armFibreEarlyCols_mem.mp hb).2.1)
      (fun hp => ⟨fun a b => D.second hp a b, fun a b => lownerRatIntegral hpv _ (hInv a b)⟩)
  obtain ⟨U,V,hU,hV',hUd,hVd,hLU,hLV,hP''⟩ :=
    armFibreReindexedPairing D.rows D.columns T vr vc ℓ Y X hY hX
      (by simpa only [D.rowDigit] using hLY) (by simpa only [D.columnDigit] using hLX) hP'
  exact ⟨U,V,hU,hV',by simpa only [hUd,hVd] using hd,hLU,hLV,hP''⟩

/-- The restricted layer at infinity: the mass line ℓ_∞ = ⟨1, 0⟩ ignores every digit. -/
theorem armFibreActualInfinityClass [CharP k p]
    (hpv : PAdicVal v p) (hϖ : Irreducible ϖ) (hP : v P = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ x : K, 0 ≤ v x → ∃ a : R, algebraMap R K a = x)
    (A : ArmFibreClass) (T : Matrix i j R) (vr : i → k) (vc : j → k)
    (D : ArmPhysicalFibreRead v T vr vc A)
    (hRheight : letI := Classical.decEq A.columns; letI := Classical.decEq A.rows
      lownerLambda_rectangularRank_height (lownerLambda_appendRow A.block.transpose
        (fun _ : A.rows => (1 : ℚ))) < p)
    (hCheight : letI := Classical.decEq A.rows; letI := Classical.decEq A.columns
      lownerLambda_rectangularRank_height (lownerLambda_appendRow A.block
        (fun _ : A.columns => (1 : ℚ))) < p)
    (hInv : ∀ i j, ¬ p ∣ (armFibreInverse A.block i j).den) :
    let ℓ : LownerLambdaMomentLine k := ⟨1, 0, Or.inl one_ne_zero⟩
    ∃ U : Submodule k (i → k), ∃ V : Submodule k (j → k),
      U ≤ (T.map re).transpose.mulVecLin.ker ∧ V ≤ (T.map re).mulVecLin.ker ∧
      armFibreCandidateCount A .infinity ≤ Module.finrank k U + Module.finrank k V ∧
      (∀ x ∈ U, ℓ.Holds (∑ i, x i) (∑ i, vr i * x i)) ∧
      (∀ x ∈ V, ℓ.Holds (∑ i, x i) (∑ i, vc i * x i)) ∧
      (∀ y x, re ∘ y ∈ U → re ∘ x ∈ V →
        (2 : WithTop ℤ) ≤ v (algebraMap R K (y ⬝ᵥ (T *ᵥ x)))) := by
  classical
  dsimp only
  let T₀ := T.submatrix D.rows D.columns
  let ℓ : LownerLambdaMomentLine k := ⟨1, 0, Or.inl one_ne_zero⟩
  have hT : T₀.map re = A.atInfinity.block.map (lownerQDigit k) := by
    ext a b; exact D.block a b
  have hp1 : p ≠ 1 := CharP.char_ne_one k p
  have hfR : (fun i : A.atInfinity.rows => A.atInfinity.level i.val - 0) =
      fun _ : A.atInfinity.rows => (1 : ℚ) := funext fun i => sub_zero _
  have hfC : (fun i : A.atInfinity.columns => A.atInfinity.level i.val - 0) =
      fun _ : A.atInfinity.columns => (1 : ℚ) := funext fun i => sub_zero _
  obtain ⟨Y,X,hY,hX,hd,hLY,hLX,hP'⟩ :=
    armFibreRestrictedClass hpv hϖ hP hvR hR A.atInfinity 0 T₀ hT
      (fun i h => False.elim h) (fun i h => False.elim h)
      (by rw [hfR]; exact hRheight)
      (by rw [hfC]; exact hCheight)
      (by simp [hp1])
      (fun i _ => by simp [ArmFibreClass.atInfinity, hp1])
      (fun i _ => by simp [ArmFibreClass.atInfinity, hp1])
      (fun a ha _ _ => False.elim (armFibreEarlyRows_mem.mp ha).2.1)
      (fun hp => ⟨fun a b => D.second hp a b, fun a b => lownerRatIntegral hpv _ (hInv a b)⟩)
  have hLY' : ∀ y ∈ Y, ℓ.Holds (∑ i, y i) (∑ i, vr (D.rows i) * y i) := by
    intro y hy
    have h := hLY y hy
    simpa [LownerLambdaMomentLine.Holds, ℓ, ArmFibreClass.atInfinity, lownerQDigit] using h
  have hLX' : ∀ x ∈ X, ℓ.Holds (∑ i, x i) (∑ i, vc (D.columns i) * x i) := by
    intro y hy
    have h := hLX y hy
    simpa [LownerLambdaMomentLine.Holds, ℓ, ArmFibreClass.atInfinity, lownerQDigit] using h
  obtain ⟨U,V,hU,hV',hUd,hVd,hLU,hLV,hP''⟩ :=
    armFibreReindexedPairing D.rows D.columns T vr vc ℓ Y X hY hX hLY' hLX' hP'
  have hc : armFibreCandidateCount A .infinity = armFibreRestrictedCount A.atInfinity 0 := rfl
  exact ⟨U,V,hU,hV',by rw [hc, hUd, hVd]; exact hd,hLU,hLV,hP''⟩

end PhysicalFibre

/-- Rational denominators and minor heights for the selected layer on
one of the finitely many rational blocks. -/
def ArmFibreClassCalibrated (A : ArmFibreClass) (p : ℕ)
    (level : ArmCountedLevel) : Prop :=
  letI := Classical.decEq A.rows
  letI := Classical.decEq A.columns
  match level with
  | .first => lownerLambda_rectangularRank_height A.block < p
  | .infinity =>
    lownerLambda_rectangularRank_height (lownerLambda_appendRow A.block.transpose
      (fun _ : A.rows => (1 : ℚ))) < p ∧
    lownerLambda_rectangularRank_height (lownerLambda_appendRow A.block
      (fun _ : A.columns => (1 : ℚ))) < p ∧
    ∀ i j, ¬ p ∣ (armFibreInverse A.block i j).den
  | .finite c =>
    lownerLambda_rectangularRank_height (lownerLambda_appendRow A.block.transpose
      (fun i : A.rows => A.level i.val - c)) < p ∧
    lownerLambda_rectangularRank_height (lownerLambda_appendRow A.block
      (fun i : A.columns => A.level i.val - c)) < p ∧
    ¬ p ∣ c.den ∧ (∀ i ∈ A.rows ∪ A.columns, ¬ p ∣ (A.level i).den) ∧
      (∀ i ∈ A.rows ∪ A.columns, ¬ p ∣ (A.level i - c).den) ∧
      ∀ i j, ¬ p ∣ (armFibreInverse A.block i j).den

/-- A bound for the denominators of the block's generalized inverse. -/
noncomputable def armFibreInverseHeight (A : ArmFibreClass) : ℕ :=
  univ.sup fun i => univ.sup fun j => (armFibreInverse A.block i j).den

theorem armFibreInverse_den {A : ArmFibreClass} {p : ℕ} (h : armFibreInverseHeight A < p) (i j) :
    ¬ p ∣ (armFibreInverse A.block i j).den := by
  intro hd
  have h1 : (armFibreInverse A.block i j).den ≤ armFibreInverseHeight A :=
    (Finset.le_sup (f := fun j => (armFibreInverse A.block i j).den) (mem_univ j)).trans
      (Finset.le_sup (f := fun i => univ.sup fun j => (armFibreInverse A.block i j).den) (mem_univ i))
  exact (h1.trans_lt h).not_ge (Nat.le_of_dvd (Rat.den_pos _) hd)

noncomputable def armFibreClassHeight (A : ArmFibreClass)
    (level : ArmCountedLevel) : ℕ := by
  letI := Classical.decEq A.rows
  letI := Classical.decEq A.columns
  exact match level with
  | .first => lownerLambda_rectangularRank_height A.block
  | .infinity => max
    (lownerLambda_rectangularRank_height (lownerLambda_appendRow A.block.transpose
      (fun _ : A.rows => (1 : ℚ))))
    (max (lownerLambda_rectangularRank_height (lownerLambda_appendRow A.block
      (fun _ : A.columns => (1 : ℚ)))) (armFibreInverseHeight A))
  | .finite c => max
    (lownerLambda_rectangularRank_height (lownerLambda_appendRow A.block.transpose
      (fun i : A.rows => A.level i.val - c)))
    (max (lownerLambda_rectangularRank_height (lownerLambda_appendRow A.block
      (fun i : A.columns => A.level i.val - c)))
      (max c.den (max ((A.rows ∪ A.columns).sup fun i => max (A.level i).den (A.level i - c).den)
        (armFibreInverseHeight A))))

theorem armFibreCalibrated_of_height (A : ArmFibreClass) (level : ArmCountedLevel)
    {p : ℕ} (h : armFibreClassHeight A level < p) :
    ArmFibreClassCalibrated A p level := by
  cases level with
  | first => exact h
  | infinity =>
    simp only [armFibreClassHeight, max_lt_iff] at h
    exact ⟨h.1, h.2.1, armFibreInverse_den h.2.2⟩
  | finite c =>
    simp only [armFibreClassHeight, max_lt_iff] at h
    have hden {a : ℚ} (ha : a.den < p) : ¬ p ∣ a.den :=
      fun hp => ha.not_ge (Nat.le_of_dvd a.den_pos hp)
    exact ⟨h.1,h.2.1,hden h.2.2.1,
      fun i hi => hden ((le_max_left _ _).trans_lt
        ((Finset.le_sup (f := fun i => max (A.level i).den (A.level i - c).den) hi).trans_lt h.2.2.2.1)),
      fun i hi => hden ((le_max_right _ _).trans_lt
        ((Finset.le_sup (f := fun i => max (A.level i).den (A.level i - c).den) hi).trans_lt h.2.2.2.1)),
      armFibreInverse_den h.2.2.2.2⟩

section FullSquareCandidate

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)} {p : ℕ}
local notation "k" => IsLocalRing.ResidueField R
local notation "P" => algebraMap R K ϖ
local notation "re" => IsLocalRing.residue R

set_option maxHeartbeats 1000000 in
/-- The full translated determinant realizes either computed candidate.
A discarded class contributes zero to the gain and leaves the same
full-square normalization debit. -/
theorem armFibreCandidateDet {d : ℕ} [CharP k p] (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v P = 1)
    (hvR : ∀ z : R, 0 ≤ v (algebraMap R K z))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (hκ : F.PolarDepth v P d)
    (hA : ∀ i j, 0 ≤ v (F.normA P d i j)) (V : ℤ → ℚ)
    (hV : ∀ t (ht : t ∈ F.nodes),
      lownerResidue hR (P ^ d * F.f t) (hκ.1 t ht) = lownerQDigit k (V t))
    (classes : Fin p → Option ArmFibreClass) (level : ArmCountedLevel) :
    let row := fun i : Fin F.n => lownerLambdaLabel hp.pos (F.xs i)
    let col := fun j : Fin F.n => lownerLambdaLabel hp.pos (F.ys j)
    let D := lownerIntegralMatrix hR (F.normA P d) hA
    let T := fun s => D.submatrix (fun i : {i : Fin F.n // row i = s} => i.val)
      (fun j : {j : Fin F.n // col j = s} => j.val)
    (∀ s A, classes s = some A → ArmFibreClassCalibrated A p level ∧
      (∀ j, A.beforePole j → j = 0 ∧ A.level j = 0) ∧
      Nonempty (ArmPhysicalFibreRead v (T s) (fun i => lownerQDigit k (V (F.xs i.val)))
        (fun j => lownerQDigit k (V (F.ys j.val))) A)) →
    let gain := ∑ s : Fin p, ((classes s).map (armFibreCandidateCount · level)).getD 0
    ((((gain : ℕ) : ℤ) - ((d + 1) * F.n : ℕ) : ℤ) : WithTop ℤ) ≤ v F.lowner.det := by
  classical
  dsimp only
  intro hRead
  let row := fun i : Fin F.n => lownerLambdaLabel hp.pos (F.xs i)
  let col := fun j : Fin F.n => lownerLambdaLabel hp.pos (F.ys j)
  let D := lownerIntegralMatrix hR (F.normA P d) hA
  let T := fun s => D.submatrix (fun i : {i : Fin F.n // row i = s} => i.val)
    (fun j : {j : Fin F.n // col j = s} => j.val)
  let score (level : ArmCountedLevel) (s : Fin p) :=
    ((classes s).map (armFibreCandidateCount · level)).getD 0
  cases level with
  | first =>
    apply armFiniteFirstNullity hp hpv hϖ hP hvR hR F hκ hA (score .first)
    dsimp only
    intro s
    cases hs : classes s with
    | none => simpa only [score,hs,Option.map_none,Option.getD_none] using (Nat.zero_le _)
    | some A =>
      obtain ⟨hheight,_,⟨M⟩⟩ := hRead s A hs
      have hCal : letI := Classical.decEq A.rows; letI := Classical.decEq A.columns
          lownerLambda_rectangularRank_height A.block < p := hheight
      have h := armFibreClassNullity hpv hϖ hP hvR hR A.block ((T s).map re)
        M.rows M.columns (fun i j => M.block i j) hCal
      change score .first s ≤ Module.finrank k ((T s).map re).mulVecLin.ker
      rw [h]
      simp [score,hs,armFibreCandidateCount]
  | infinity =>
    let ℓ : LownerLambdaMomentLine k := ⟨1, 0, Or.inl one_ne_zero⟩
    apply armFiniteRestrictedGain hp hpv hϖ hP hvR hR F hκ hA V hV ℓ (score .infinity)
    dsimp only
    intro s
    cases hs : classes s with
    | none => exact Or.inl (by simp [score,hs])
    | some A =>
      obtain ⟨hheight,_,⟨M⟩⟩ := hRead s A hs
      dsimp [ArmFibreClassCalibrated] at hheight
      obtain ⟨hr,hc,hInv⟩ := hheight
      obtain ⟨Y,X,hY,hX,hd,hLY,hLX,hPair⟩ :=
        armFibreActualInfinityClass hpv hϖ hP hvR hR A (T s) _ _ M hr hc hInv
      refine Or.inr ⟨Y,X,hY,hX,?_,hLY,hLX,hPair⟩
      simpa only [score,hs,Option.map_some,Option.getD_some,armFibreCandidateCount] using hd
  | finite c =>
    let ℓ : LownerLambdaMomentLine k := ⟨-lownerQDigit k c, 1, Or.inr one_ne_zero⟩
    apply armFiniteRestrictedGain hp hpv hϖ hP hvR hR F hκ hA V hV ℓ (score (.finite c))
    dsimp only
    intro s
    cases hs : classes s with
    | none => exact Or.inl (by simp [score,hs])
    | some A =>
      obtain ⟨hheight,hEarly,⟨M⟩⟩ := hRead s A hs
      dsimp [ArmFibreClassCalibrated] at hheight
      obtain ⟨hr,hc,hcDen,hVDen,hSub,hInv⟩ := hheight
      obtain ⟨Y,X,hY,hX,hd,hLY,hLX,hPair⟩ :=
        armFibreActualRestrictedClass hpv hϖ hP hvR hR A c (T s) _ _ M
          (fun j hj => (hEarly j hj).1) (fun j hj => (hEarly j hj).2)
          hr hc hcDen hVDen hSub hInv
      refine Or.inr ⟨Y,X,hY,hX,?_,hLY,hLX,hPair⟩
      simpa only [score,hs,Option.map_some,Option.getD_some,armFibreCandidateCount] using hd

end FullSquareCandidate

#print axioms armFibreActualRestrictedClass
#print axioms armFibreCandidateDet

end CatalanCore.Uniform.Content.Generic.UR
