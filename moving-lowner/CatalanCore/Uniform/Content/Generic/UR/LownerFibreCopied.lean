module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaLevels
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaCrossPair
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaFibreSpaces
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR.Copied

open Finset Matrix CatalanCore.Uniform.Content.Generic.HOL


/- The unique nonnegative representative of the prime residue of a
compiled node. -/
/-- Copied from `UR/RowLownerLambdaLabels.lean:13`. -/
def lownerLambdaLabel {p : ℕ} (hp : 0 < p) (t : ℤ) : Fin p := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  let a := t % (p : ℤ)
  have ha := Int.toNat_of_nonneg (Int.emod_nonneg t hp'.ne')
  have hlt := Int.emod_lt_of_pos t hp'
  refine ⟨a.toNat, ?_⟩
  rw [← ha] at hlt
  exact_mod_cast hlt

/-- Copied from `UR/RowLownerLambdaLabels.lean:22`. -/
theorem lownerLambda_label_cast {p : ℕ} (hp : 0 < p) (t : ℤ) :
    ((lownerLambdaLabel hp t).val : ℤ) = t % (p : ℤ) := by
  change ((t % (p : ℤ)).toNat : ℤ) = _
  exact Int.toNat_of_nonneg (Int.emod_nonneg t (by exact_mod_cast hp.ne'))

/-- Copied from `UR/RowLownerLambdaLabels.lean:27`. -/
theorem lownerLambda_label_eq_iff {p : ℕ} (hp : 0 < p) {t : ℤ} {σ : Fin p} :
    lownerLambdaLabel hp t = σ ↔ t % (p : ℤ) = (σ.val : ℤ) := by
  rw [← lownerLambda_label_cast hp t]
  exact ⟨fun h => by rw [h], fun h => Fin.ext (Int.ofNat_injective h)⟩

/- This identification leaves the underlying matrix index unchanged. -/
/-- Copied from `UR/RowLownerLambdaLabels.lean:33`. -/
def lownerLambda_label_fibre_equiv {p m : ℕ} (hp : 0 < p) (xs : Fin m → ℤ) (σ : Fin p) :
    {i : Fin m // lownerLambdaLabel hp (xs i) = σ} ≃
      {i : Fin m // xs i % (p : ℤ) = (σ.val : ℤ)} :=
  Equiv.subtypeEquivRight (fun _ => lownerLambda_label_eq_iff hp)

section

variable {r c k : Type*} [Fintype r] [Fintype c] [Field k]

/- Adjoin a moment row to a first block. Its kernel retains exactly
the block-kernel vectors annihilated by that moment row. -/
/-- Copied from `UR/RowLownerLambdaLevelRanks.lean:18`. -/
def lownerLambda_appendRow (A : Matrix r c k) (w : c → k) : Matrix (r ⊕ Unit) c k :=
  fun i j => Sum.elim (fun a => A a j) (fun _ => w j) i

/-- Copied from `UR/RowLownerLambdaLevelRanks.lean:21`. -/
theorem lownerLambda_appendRow_mulVec_zero (A : Matrix r c k) (w : c → k) (x : c → k) :
    lownerLambda_appendRow A w *ᵥ x = 0 ↔ A *ᵥ x = 0 ∧ (∑ j, w j * x j) = 0 := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), congrFun h (Sum.inr ())⟩
  · rintro ⟨h, h'⟩
    funext i
    rcases i with i | i
    · exact congrFun h i
    · exact h'

end

section

variable {r c : Type*} [Fintype r] [Fintype c]

/- The held dimension is read by a rectangular augmented rank, so
specializing the true rank also specializes the drop at that level. -/
/-- Copied from `UR/RowLownerLambdaLevelRanks.lean:40`. -/
theorem lownerLambda_held_eq_rank (A : Matrix r c ℚ) (w : c → ℚ) (z : ℚ) :
    lownerLambdaHeld A w z =
      Fintype.card c - (lownerLambda_appendRow A (fun i => w i - z)).rank := by
  let B := lownerLambda_appendRow A (fun i => w i - z)
  let H := A.mulVecLin.ker
  let L := lownerLambdaLevelLoad A w z
  have hker : L.ker.map H.subtype = B.mulVecLin.ker := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change B *ᵥ (y : c → ℚ) = 0
      apply (lownerLambda_appendRow_mulVec_zero A _ _).mpr
      refine ⟨y.property, ?_⟩
      change L y = 0 at hy
      rwa [lownerLambdaLevelLoad_apply] at hy
    · intro hx
      change B *ᵥ x = 0 at hx
      obtain ⟨hx₁, hx₂⟩ := (lownerLambda_appendRow_mulVec_zero A _ _).mp hx
      let y : H := ⟨x, hx₁⟩
      refine ⟨y, ?_, rfl⟩
      change L y = 0
      exact (lownerLambdaLevelLoad_apply A w z y).trans hx₂
  have hr := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hr
  change Module.finrank ℚ L.ker = Fintype.card c - B.rank
  rw [← Submodule.finrank_map_subtype_eq H, hker]
  omega

end

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)} {p d : ℕ}

local notation "k" => IsLocalRing.ResidueField R
local notation "P" => algebraMap R K ϖ
local notation "re" => IsLocalRing.residue R

/- Distinct retained residue fibres pair to zero at the second digit
when their selected moments lie on the common line. -/
/-- Copied from `UR/RowLownerLambdaFibrePairing.lean:24`. -/
theorem lownerLambda_cross_fibre_pairing
    (hp : p.Prime) (hpv : PAdicVal v p) (hϖ : Irreducible ϖ)
    (hP : v P = 1) (hvR : ∀ z : R, 0 ≤ v (algebraMap R K z))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (hκ : F.PolarDepth v P d)
    (V : ℤ → ℚ)
    (hV : ∀ t (ht : t ∈ F.nodes),
      lownerResidue hR (P ^ d * F.f t) (hκ.1 t ht) = lownerQDigit k (V t))
    (σ τ : Fin p) (hστ : σ ≠ τ)
    (y : {i : Fin F.n // lownerLambdaLabel hp.pos (F.xs i) = σ} → R)
    (x : {j : Fin F.n // lownerLambdaLabel hp.pos (F.ys j) = τ} → R)
    (L : LownerLambdaMomentLine k)
    (hy : L.Holds (∑ i, re (y i)) (∑ i, lownerQDigit k (V (F.xs i.val)) * re (y i)))
    (hx : L.Holds (∑ j, re (x j)) (∑ j, lownerQDigit k (V (F.ys j.val)) * re (x j))) :
    (2 : WithTop ℤ) ≤ v (∑ i, ∑ j, algebraMap R K (y i) * F.normA P d i.val j.val *
      algebraMap R K (x j)) := by
  classical
  letI : CharP k p := lownerResidueChar hp (lownerPrime_irreducible hp hpv hϖ hP hvR)
  let a := fun i : Fin F.n => F.xs i % (p : ℤ)
  let b := fun j : Fin F.n => F.ys j % (p : ℤ)
  have hneq : (σ.val : ℤ) ≠ (τ.val : ℤ) := fun h => hστ (Fin.ext (Int.ofNat_injective h))
  have hs (i : {i : Fin F.n // lownerLambdaLabel hp.pos (F.xs i) = σ})
      (j : {j : Fin F.n // lownerLambdaLabel hp.pos (F.ys j) = τ}) :
      a i.val ≠ b j.val := by
    simpa only [a, b, (lownerLambda_label_eq_iff hp.pos).mp i.property,
      (lownerLambda_label_eq_iff hp.pos).mp j.property] using hneq
  let δ : k := ((τ.val : ℤ) - (σ.val : ℤ) : ℤ)
  have hδ : δ ≠ 0 := by
    intro h
    have he := (CharP.intCast_eq_zero_iff k p _).mp h
    have hz := (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (Int.dvd_iff_emod_eq_zero.mp he)
    have ht : (τ.val : ℤ) < p := by exact_mod_cast τ.isLt
    have hσ : (σ.val : ℤ) < p := by exact_mod_cast σ.isLt
    rw [Int.emod_eq_of_lt (by omega) ht, Int.emod_eq_of_lt (by omega) hσ] at hz
    exact hneq hz.symm
  have hmod (t : ℤ) : ((t % (p : ℤ) : ℤ) : k) = (t : k) := by
    conv_rhs => rw [← Int.emod_add_ediv_mul t (p : ℤ)]
    simp
  let A := fun (i : {i : Fin F.n // lownerLambdaLabel hp.pos (F.xs i) = σ})
      (j : {j : Fin F.n // lownerLambdaLabel hp.pos (F.ys j) = τ}) => F.normA P d i.val j.val
  apply lownerLambda_cross_pair_val hϖ hP hvR hR A y x L
    (fun i => lownerQDigit k (V (F.xs i.val))) (fun j => lownerQDigit k (V (F.ys j.val))) δ
    (fun i j => lownerAcross_integral hpv hP F d hκ i.val j.val (hs i j)) _ hy hx
  intro i j
  have he := lownerLambda_second_form_across hpv hϖ hP hR F hκ i.val j.val (hs i j) V hV
  have hi : (F.xs i.val : k) = (σ.val : k) := by
    rw [← hmod, (lownerLambda_label_eq_iff hp.pos).mp i.property, Int.cast_natCast]
  have hj : (F.ys j.val : k) = (τ.val : k) := by
    rw [← hmod, (lownerLambda_label_eq_iff hp.pos).mp j.property, Int.cast_natCast]
  rw [Int.cast_sub, hi, hj] at he
  have hδdef : δ = (τ.val : k) - (σ.val : k) := by simp [δ]
  rw [← hδdef] at he
  rw [← he, ← mul_assoc, inv_mul_cancel₀ hδ, one_mul]

end

/- The ambient pairing of two projected lifts equals the pairing on
their two actual residue fibres. -/
/-- Copied from `UR/RowLownerLambdaRestrictedPair.lean:14`. -/
theorem lownerLambda_project_pair {R K i j s : Type*} [CommRing R] [CommRing K]
    [Fintype i] [Fintype j] [DecidableEq s]
    (f : R →+* K) (A : Matrix i j R) (row : i → s) (col : j → s)
    (a b : s) (y : i → R) (x : j → R) :
    f (lownerLambdaClassProject row y a ⬝ᵥ (A *ᵥ lownerLambdaClassProject col x b)) =
      ∑ u : {u : i // row u = a}, ∑ t : {t : j // col t = b},
        f (y u.val) * f (A u.val t.val) * f (x t.val) := by
  classical
  simp only [dotProduct, Matrix.mulVec, map_sum, map_mul]
  refine Finset.sum_congr_set {u : i | row u = a} _ _ ?_ ?_
  · intro u hu
    change row u = a at hu
    simp only [lownerLambdaClassProject, hu, ite_true, Finset.mul_sum]
    refine Finset.sum_congr_set {t : j | col t = b} _ _ ?_ ?_
    · intro t ht
      change col t = b at ht
      simp [ht, mul_assoc]
    · intro t ht
      change col t ≠ b at ht
      simp [ht]
  · intro u hu
    change row u ≠ a at hu
    simp [lownerLambdaClassProject, hu]

/- On a complete retained residue fibre, actual matrix indices and
reader period indices are equivalent. -/
/-- Copied from `UR/RowLownerLambdaFibreIndex.lean:13`. -/
noncomputable def lownerLambda_fibre_index {m : ℕ} (xs : Fin m → ℤ)
    (hinj : Function.Injective xs) {p σ : ℕ} (hp : 0 < p) (hσ : σ < p)
    (J : Finset ℕ)
    (hJ : (Finset.univ.image xs).filter (fun t => t % (p : ℤ) = (σ : ℤ)) =
      J.image (fun j : ℕ => ((σ + p * j : ℕ) : ℤ))) :
    {e : J ≃ {i : Fin m // xs i % (p : ℤ) = (σ : ℤ)} //
      ∀ j : J, xs (e j).val = ((σ + p * j.val : ℕ) : ℤ)} := by
  classical
  let a := fun j : ℕ => ((σ + p * j : ℕ) : ℤ)
  have ha : Function.Injective a := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel (Int.ofNat_injective hij))
  have hx (j : J) : ∃ i : Fin m, xs i = a j := by
    have he : a j ∈ J.image a := Finset.mem_image_of_mem a j.property
    rw [← hJ] at he
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
    exact ⟨i, hi⟩
  let b (j : J) := (hx j).choose
  have hb (j : J) : xs (b j) = a j := (hx j).choose_spec
  have hm (j : J) : xs (b j) % (p : ℤ) = (σ : ℤ) := by
    rw [hb]
    change ((σ + p * j.val : ℕ) : ℤ) % (p : ℤ) = _
    rw [← Int.natCast_mod]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hσ]
  refine ⟨Equiv.ofBijective (fun j => ⟨b j, hm j⟩) ⟨?_, ?_⟩, ?_⟩
  · intro i j h
    have he : b i = b j := congrArg Subtype.val h
    apply Subtype.ext
    apply ha
    rw [← hb i, ← hb j, he]
  · intro i
    have hx' : xs i.val ∈ (Finset.univ.image xs).filter (fun t => t % (p : ℤ) = (σ : ℤ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem xs (Finset.mem_univ _), i.property⟩
    rw [hJ] at hx'
    obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp hx'
    refine ⟨⟨j, hj⟩, Subtype.ext (hinj ?_)⟩
    exact (hb ⟨j, hj⟩).trans hje
  · intro j
    exact hb j

/- One parity of the integer points in a phase interval, with half-open
endpoints. A genuine residue class uses the representatives below p. -/
/-- Copied from `UR/RowLownerLambdaResidueWindows.lean:14`. -/
noncomputable def lownerLambdaParityResidues (p : ℕ) (l r : ℝ) (b : ℤ) : Finset ℤ :=
  (Finset.Ioc ⌊((p : ℝ) * l - b) / 2⌋ ⌊((p : ℝ) * r - b) / 2⌋).image (fun k => 2 * k + b)

/-- Copied from `UR/RowLownerLambdaResidueWindows.lean:17`. -/
theorem lownerLambdaParityResidues_mem_iff (p : ℕ) (l r : ℝ) {b σ : ℤ}
    (h₀ : 0 ≤ b) (h₁ : b < 2) :
    σ ∈ lownerLambdaParityResidues p l r b ↔
      σ % 2 = b ∧ (p : ℝ) * l < (σ : ℝ) ∧ (σ : ℝ) ≤ (p : ℝ) * r := by
  unfold lownerLambdaParityResidues
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hlk, hkr⟩ := Finset.mem_Ioc.mp hk
    have hll := (Int.floor_lt.mp hlk)
    have hrr := Int.le_floor.mp hkr
    refine ⟨by omega, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
  · rintro ⟨hpar, hl, hr⟩
    let k := σ / 2
    have he : 2 * k + b = σ := by
      dsimp [k]
      omega
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr ?_, Int.le_floor.mpr ?_⟩, he⟩
    · have he' : 2 * (k : ℝ) + (b : ℝ) = (σ : ℝ) := by exact_mod_cast he
      linarith
    · have he' : 2 * (k : ℝ) + (b : ℝ) = (σ : ℝ) := by exact_mod_cast he
      linarith

/- Each phase window has half the ordinary integer count in each
parity, up to one unit. -/
/-- Copied from `UR/RowLownerLambdaResidueWindows.lean:46`. -/
theorem lownerLambdaParityResidues_error (p : ℕ) {l r : ℝ} (hlr : l ≤ r) (b : ℤ) :
    |((lownerLambdaParityResidues p l r b).card : ℝ) - (p : ℝ) * (r - l) / 2| ≤ 1 := by
  let L := ((p : ℝ) * l - b) / 2
  let R := ((p : ℝ) * r - b) / 2
  have hLR : L ≤ R := by
    dsimp [L, R]
    have h := mul_le_mul_of_nonneg_left hlr (Nat.cast_nonneg (α := ℝ) p)
    linarith
  have hf : ⌊L⌋ ≤ ⌊R⌋ := Int.floor_mono hLR
  have hcard : (lownerLambdaParityResidues p l r b).card = (⌊R⌋ - ⌊L⌋).toNat := by
    unfold lownerLambdaParityResidues
    rw [Finset.card_image_of_injective, Int.card_Ioc]
    intro i j he
    change 2 * i + b = 2 * j + b at he
    omega
  have hcardR : ((lownerLambdaParityResidues p l r b).card : ℝ) =
      (⌊R⌋ : ℝ) - (⌊L⌋ : ℝ) := by
    rw [hcard, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hf), Int.cast_sub]
  rw [hcardR, show (p : ℝ) * (r - l) / 2 = R - L by dsimp [L, R]; ring]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [Int.floor_le R, Int.floor_le L, Int.lt_floor_add_one R, Int.lt_floor_add_one L]
  · linarith [Int.floor_le R, Int.floor_le L, Int.lt_floor_add_one R, Int.lt_floor_add_one L]

end CatalanCore.Uniform.Content.Generic.UR.Copied
