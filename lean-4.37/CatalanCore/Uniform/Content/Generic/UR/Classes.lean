module

public import CatalanCore.Uniform.Content.Generic.UR.PointForm
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The p-class decomposition (R1) and the local datum δ(C)

At `x = p/n` the points of a node family fall into classes modulo `x`: `β + ℤx` for a one-sided
family (labels `β ∈ [0, x)`), the pair `±β + ℤx` for a reflected family (labels `β ∈ [0, x/2]`).
(At integer data a class is a residue class of the lattice index modulo `p`: `mem_Cls1_div_iff`.)

* `exists_unique_label`, `disjoint_Cls`, `support_eq_iUnion`: the classes partition the points of a
  family (UR §4 step 1, the disc decomposition `ℒ = Σ_C ℒ_C`).
* `NodeFamily.datum`: the local datum `δ(C)` read by the local table (§3 R1): window counts with the
  window orders (`wins`: node counts in every order window, hence net order, pole slots and the ordered
  list of node orders), the first-period flag, the coefficient sums on the class, the jet order `J`, the
  order at `β`, the dead flag (start `A₀`) and the first-digit sum (jet row).  It is a function of the
  class: `datum_congr`, `datum_shift`, `datum_neg`.
* Structural cells (R5): the window counts are floors, hence functions of the sign data of `β` against
  the affine forms `T - q x`, `(q+1) x - T` (`SameCell`); `datumAt_shape_eq` states that `δ` is constant
  on a cell, and `datumAt_shape_eq_of_between` that the cell of an x-interval free of `breaks` (the
  crossings of the forms, `x = D/m`) has endpoints affine in `x` with the order of the forms constant
  (`eval_le_preserved`, `eval_lt_preserved`).
-/

namespace CatalanCore.Uniform.Content.Generic.UR

/-! ### Classes modulo `x` -/

/-- The one-sided class `β + ℤ x`. -/
def Cls1 (β x : ℚ) : Set ℚ := {y | ∃ k : ℤ, y = β + k * x}

/-- The class of `β` modulo `x`: `β + ℤx`, or the pair `±β + ℤx` of a reflected family. -/
def Cls (refl : Bool) (β x : ℚ) : Set ℚ := {y | y ∈ Cls1 β x ∨ (refl = true ∧ y ∈ Cls1 (-β) x)}

lemma Cls_false (β x : ℚ) : Cls false β x = Cls1 β x := by
  ext y; simp [Cls]

lemma Cls_true (β x : ℚ) : Cls true β x = Cls1 β x ∪ Cls1 (-β) x := by
  ext y; simp [Cls]

/-- The representative of `β` in `[0, x)`. -/
def rep1 (x β : ℚ) : ℚ := β - ⌊β / x⌋ * x

lemma rep1_nonneg {x : ℚ} (hx : 0 < x) (β : ℚ) : 0 ≤ rep1 x β :=
  Int.sub_floor_div_mul_nonneg β hx

lemma rep1_lt {x : ℚ} (hx : 0 < x) (β : ℚ) : rep1 x β < x :=
  Int.sub_floor_div_mul_lt β hx

lemma rep1_add_int_mul {x : ℚ} (hx : 0 < x) (β : ℚ) (k : ℤ) :
    rep1 x (β + k * x) = rep1 x β := by
  have hx0 : x ≠ 0 := hx.ne'
  have h : ⌊(β + k * x) / x⌋ = ⌊β / x⌋ + k := by
    have : (β + k * x) / x = β / x + (k : ℚ) := by field_simp
    rw [this, Int.floor_add_intCast]
  unfold rep1
  rw [h]; push_cast; ring

lemma rep1_of_mem {x β : ℚ} (hx : 0 < x) (h0 : 0 ≤ β) (h1 : β < x) : rep1 x β = β := by
  have : ⌊β / x⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    exact ⟨div_nonneg h0 hx.le, (div_lt_one hx).mpr h1⟩
  simp [rep1, this]

lemma mem_Cls1_iff {x : ℚ} (hx : 0 < x) (y β : ℚ) : y ∈ Cls1 β x ↔ rep1 x y = rep1 x β := by
  constructor
  · rintro ⟨k, rfl⟩; exact rep1_add_int_mul hx β k
  · intro h
    refine ⟨⌊y / x⌋ - ⌊β / x⌋, ?_⟩
    unfold rep1 at h
    push_cast
    linarith

/-- The representative of the reflected class of `β` in `[0, x/2]`. -/
def rep2 (x β : ℚ) : ℚ := min (rep1 x β) (x - rep1 x β)

lemma rep1_neg {x : ℚ} (hx : 0 < x) (β : ℚ) :
    rep1 x (-β) = if rep1 x β = 0 then 0 else x - rep1 x β := by
  have hk : -β = -(rep1 x β) + ((-⌊β / x⌋ : ℤ) : ℚ) * x := by
    unfold rep1; push_cast; ring
  rw [hk, rep1_add_int_mul hx]
  have h0 := rep1_nonneg hx β
  have h1 := rep1_lt hx β
  generalize rep1 x β = s at *
  by_cases h : s = 0
  · subst h; simp [rep1]
  · rw [if_neg h]
    have hs0 : 0 < s := lt_of_le_of_ne h0 (Ne.symm h)
    have hf : ⌊-s / x⌋ = -1 := by
      rw [Int.floor_eq_iff]
      constructor
      · push_cast; rw [le_div_iff₀ hx]; linarith
      · push_cast; rw [div_lt_iff₀ hx]; linarith
    unfold rep1; rw [hf]; push_cast; ring

lemma mem_Cls_true_iff {x : ℚ} (hx : 0 < x) (y β : ℚ) :
    y ∈ Cls true β x ↔ rep2 x y = rep2 x β := by
  rw [Cls_true]
  simp only [Set.mem_union, mem_Cls1_iff hx, rep1_neg hx]
  unfold rep2
  have hr0 := rep1_nonneg hx y
  have hr1 := rep1_lt hx y
  have hs0 := rep1_nonneg hx β
  have hs1 := rep1_lt hx β
  generalize rep1 x y = r at *
  generalize rep1 x β = s at *
  constructor
  · rintro (h | h)
    · rw [h]
    · by_cases hs : s = 0
      · rw [if_pos hs] at h; rw [h, hs]
      · rw [if_neg hs] at h
        rw [h, show x - (x - s) = s by ring, min_comm]
  · intro h
    have key : r = s ∨ r = x - s := by
      rcases min_choice r (x - r) with h1 | h1 <;> rcases min_choice s (x - s) with h2 | h2 <;>
        rw [h1, h2] at h
      · left; exact h
      · right; exact h
      · right; linarith
      · left; linarith
    by_cases hs : s = 0
    · rw [if_pos hs]
      rcases key with k | k
      · left; exact k
      · exfalso; rw [hs] at k; linarith
    · rw [if_neg hs]; exact key

lemma rep2_of_mem {x β : ℚ} (hx : 0 < x) (h0 : 0 ≤ β) (h1 : β ≤ x / 2) : rep2 x β = β := by
  have : rep1 x β = β := rep1_of_mem hx h0 (by linarith)
  unfold rep2; rw [this]
  exact min_eq_left (by linarith)

/-- The representative of a class (the label of the class). -/
def rep (refl : Bool) (x β : ℚ) : ℚ := if refl then rep2 x β else rep1 x β

/-- The label range: `[0, x)` one-sided, `[0, x/2]` reflected. -/
def Lab (refl : Bool) (x : ℚ) : Set ℚ := if refl then Set.Icc 0 (x / 2) else Set.Ico 0 x

lemma mem_Cls_iff {x : ℚ} (hx : 0 < x) (refl : Bool) (y β : ℚ) :
    y ∈ Cls refl β x ↔ rep refl x y = rep refl x β := by
  cases refl
  · rw [Cls_false, mem_Cls1_iff hx]; simp [rep]
  · rw [mem_Cls_true_iff hx]; simp [rep]

lemma rep_mem_Lab {x : ℚ} (hx : 0 < x) (refl : Bool) (β : ℚ) : rep refl x β ∈ Lab refl x := by
  cases refl
  · show rep1 x β ∈ Set.Ico 0 x
    exact ⟨rep1_nonneg hx β, rep1_lt hx β⟩
  · show rep2 x β ∈ Set.Icc 0 (x / 2)
    have h0 := rep1_nonneg hx β
    have h1 := rep1_lt hx β
    unfold rep2
    refine ⟨le_min h0 (by linarith), ?_⟩
    rcases le_total (rep1 x β) (x - rep1 x β) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

lemma rep_of_mem_Lab {x β : ℚ} (hx : 0 < x) (refl : Bool) (h : β ∈ Lab refl x) :
    rep refl x β = β := by
  cases refl
  · have h' : β ∈ Set.Ico 0 x := h
    show rep1 x β = β
    exact rep1_of_mem hx h'.1 h'.2
  · have h' : β ∈ Set.Icc 0 (x / 2) := h
    show rep2 x β = β
    exact rep2_of_mem hx h'.1 h'.2

lemma mem_Cls_self (refl : Bool) (β x : ℚ) : β ∈ Cls refl β x :=
  Or.inl ⟨0, by simp⟩

/-- Every point lies in exactly one class with a label (R1). -/
theorem exists_unique_label {x : ℚ} (hx : 0 < x) (refl : Bool) (y : ℚ) :
    ∃! β, β ∈ Lab refl x ∧ y ∈ Cls refl β x := by
  refine ⟨rep refl x y, ⟨rep_mem_Lab hx refl y, ?_⟩, ?_⟩
  · rw [mem_Cls_iff hx, rep_of_mem_Lab hx refl (rep_mem_Lab hx refl y)]
  · rintro β ⟨hβ, hy⟩
    rw [mem_Cls_iff hx, rep_of_mem_Lab hx refl hβ] at hy
    exact hy.symm

/-- Distinct labels give disjoint classes. -/
theorem disjoint_Cls {x : ℚ} (hx : 0 < x) (refl : Bool) {β β' : ℚ} (hβ : β ∈ Lab refl x)
    (hβ' : β' ∈ Lab refl x) (hne : β ≠ β') : Disjoint (Cls refl β x) (Cls refl β' x) := by
  rw [Set.disjoint_left]
  intro y h1 h2
  rw [mem_Cls_iff hx, rep_of_mem_Lab hx refl hβ] at h1
  rw [mem_Cls_iff hx, rep_of_mem_Lab hx refl hβ'] at h2
  exact hne (h1.symm.trans h2)

/-- The classes (labelled) partition any set of points, in particular the points of a family. -/
theorem eq_iUnion_inter {x : ℚ} (hx : 0 < x) (refl : Bool) (S : Set ℚ) :
    S = ⋃ β ∈ Lab refl x, (S ∩ Cls refl β x) := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
  constructor
  · intro hy
    exact ⟨rep refl x y, rep_mem_Lab hx refl y, hy,
      by rw [mem_Cls_iff hx, rep_of_mem_Lab hx refl (rep_mem_Lab hx refl y)]⟩
  · rintro ⟨β, _, hy, _⟩; exact hy

/-- Two classes with the same set of points have the same label. -/
lemma rep_eq_of_Cls_eq {x : ℚ} (hx : 0 < x) (refl : Bool) {β β' : ℚ}
    (h : Cls refl β x = Cls refl β' x) : rep refl x β = rep refl x β' := by
  have : β ∈ Cls refl β' x := h ▸ mem_Cls_self refl β x
  exact ((mem_Cls_iff hx refl β β').mp this)

lemma rep_shift {x : ℚ} (hx : 0 < x) (refl : Bool) (β : ℚ) (k : ℤ) :
    rep refl x (β + k * x) = rep refl x β := by
  cases refl
  · simp [rep, rep1_add_int_mul hx]
  · have h : rep2 x (β + k * x) = rep2 x β := by unfold rep2; rw [rep1_add_int_mul hx]
    simpa [rep] using h

lemma rep_neg {x : ℚ} (hx : 0 < x) (β : ℚ) : rep true x (-β) = rep true x β :=
  (mem_Cls_iff hx true (-β) β).mp (Or.inr ⟨rfl, ⟨0, by simp⟩⟩)

/-- At integer data, the class of `r/n` modulo `p/n` is the residue class of the lattice index
modulo `p`. -/
theorem mem_Cls1_div_iff {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r j : ℤ) :
    ((j : ℚ) / n) ∈ Cls1 ((r : ℚ) / n) ((p : ℚ) / n) ↔ (p : ℤ) ∣ j - r := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · rintro ⟨k, hk⟩
    have h2 : (j : ℚ) = r + k * p := by
      field_simp at hk; linarith
    refine ⟨k, ?_⟩
    have : ((j - r : ℤ) : ℚ) = ((p * k : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h : (j : ℚ) = r + p * k := by exact_mod_cast (by linarith : j = r + p * k)
    rw [h]; ring

/-! ### Window counts -/

/-- The number of points of the class in the window `(a, b]`. -/
noncomputable def classCount (refl : Bool) (β x a b : ℚ) : ℕ :=
  (Cls refl β x ∩ Set.Ioc a b).ncard

lemma Cls1_inter_Ioc {x : ℚ} (hx : 0 < x) (β a b : ℚ) :
    Cls1 β x ∩ Set.Ioc a b =
      (fun k : ℤ => β + k * x) '' ↑(Finset.Ioc ⌊(a - β) / x⌋ ⌊(b - β) / x⌋) := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_image, Finset.coe_Ioc, Set.mem_Ioc, Cls1,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨k, rfl⟩, h1, h2⟩
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · rw [Int.floor_lt, div_lt_iff₀ hx]; linarith
    · rw [Int.le_floor, le_div_iff₀ hx]; linarith
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨k, rfl⟩, ?_, ?_⟩
    · rw [Int.floor_lt, div_lt_iff₀ hx] at h1; linarith
    · rw [Int.le_floor, le_div_iff₀ hx] at h2; linarith

lemma ncard_Cls1_inter_Ioc {x : ℚ} (hx : 0 < x) (β a b : ℚ) :
    (Cls1 β x ∩ Set.Ioc a b).ncard = (⌊(b - β) / x⌋ - ⌊(a - β) / x⌋).toNat := by
  have hinj : Function.Injective (fun k : ℤ => β + k * x) := by
    intro k k' h
    have h0 : β + (k : ℚ) * x = β + (k' : ℚ) * x := h
    have h' : (k : ℚ) * x = k' * x := by linarith
    have : (k : ℚ) = k' := mul_right_cancel₀ hx.ne' h'
    exact_mod_cast this
  rw [Cls1_inter_Ioc hx, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Int.card_Ioc]

lemma finite_Cls1_inter_Ioc {x : ℚ} (hx : 0 < x) (β a b : ℚ) : (Cls1 β x ∩ Set.Ioc a b).Finite := by
  rw [Cls1_inter_Ioc hx]; exact (Finset.finite_toSet _).image _

lemma classCount_false {x : ℚ} (hx : 0 < x) (β a b : ℚ) :
    classCount false β x a b = (⌊(b - β) / x⌋ - ⌊(a - β) / x⌋).toNat := by
  unfold classCount; rw [Cls_false, ncard_Cls1_inter_Ioc hx]

lemma not_int_mul_of_gen {x β : ℚ} (hx : 0 < x) (h0 : 0 < β) (h1 : 2 * β < x) (k : ℤ) :
    2 * β ≠ k * x := by
  intro h
  rcases le_or_gt k 0 with hk | hk
  · have : (k : ℚ) ≤ 0 := by exact_mod_cast hk
    nlinarith
  · have : (1 : ℚ) ≤ k := by exact_mod_cast hk
    nlinarith

lemma classCount_true {x : ℚ} (hx : 0 < x) {β : ℚ} (h0 : 0 < β) (h1 : 2 * β < x) (a b : ℚ) :
    classCount true β x a b =
      (⌊(b - β) / x⌋ - ⌊(a - β) / x⌋).toNat + (⌊(b + β) / x⌋ - ⌊(a + β) / x⌋).toNat := by
  unfold classCount
  rw [Cls_true, Set.union_inter_distrib_right]
  have hd : Disjoint (Cls1 β x ∩ Set.Ioc a b) (Cls1 (-β) x ∩ Set.Ioc a b) := by
    rw [Set.disjoint_left]
    rintro y ⟨⟨k, hk⟩, _⟩ ⟨⟨k', hk'⟩, _⟩
    exact not_int_mul_of_gen hx h0 h1 (k' - k) (by push_cast; linarith)
  rw [Set.ncard_union_eq hd (finite_Cls1_inter_Ioc hx _ _ _) (finite_Cls1_inter_Ioc hx _ _ _),
    ncard_Cls1_inter_Ioc hx, ncard_Cls1_inter_Ioc hx]
  simp only [sub_neg_eq_add]

/-! ### Floors against the affine forms `T - q x` and `(q+1) x - T` -/

/-- `q_T(x) = ⌊T/x⌋`. -/
def qT (T x : ℚ) : ℤ := ⌊T / x⌋

/-- The breakpoint form `φ_T(x) = T - q_T(x) x ∈ [0, x)`. -/
def phi (T x : ℚ) : ℚ := T - (qT T x : ℚ) * x

/-- The breakpoint form `ψ_T(x) = x - φ_T(x) = (q_T + 1) x - T`. -/
def psi (T x : ℚ) : ℚ := x - phi T x

lemma phi_nonneg {x : ℚ} (hx : 0 < x) (T : ℚ) : 0 ≤ phi T x :=
  Int.sub_floor_div_mul_nonneg T hx

lemma phi_lt {x : ℚ} (hx : 0 < x) (T : ℚ) : phi T x < x :=
  Int.sub_floor_div_mul_lt T hx

lemma floor_sub_eq {x : ℚ} (hx : 0 < x) (T β : ℚ) (h0 : 0 ≤ β) (h1 : β < x) :
    ⌊(T - β) / x⌋ = qT T x - (if β ≤ phi T x then 0 else 1) := by
  have hp0 := phi_nonneg hx T
  have hp1 := phi_lt hx T
  have hphi : phi T x = T - (qT T x : ℚ) * x := rfl
  by_cases hb : β ≤ phi T x
  · rw [if_pos hb, sub_zero, Int.floor_eq_iff, le_div_iff₀ hx, div_lt_iff₀ hx]
    constructor <;> nlinarith
  · rw [if_neg hb, Int.floor_eq_iff, le_div_iff₀ hx, div_lt_iff₀ hx]
    push_cast
    constructor <;> nlinarith

lemma floor_add_eq {x : ℚ} (hx : 0 < x) (T β : ℚ) (h0 : 0 ≤ β) (h1 : β < x) :
    ⌊(T + β) / x⌋ = qT T x + (if β < psi T x then 0 else 1) := by
  have hp0 := phi_nonneg hx T
  have hp1 := phi_lt hx T
  have hphi : phi T x = T - (qT T x : ℚ) * x := rfl
  have hpsi : psi T x = x - phi T x := rfl
  by_cases hb : β < psi T x
  · rw [if_pos hb, add_zero, Int.floor_eq_iff, le_div_iff₀ hx, div_lt_iff₀ hx]
    constructor <;> nlinarith
  · rw [if_neg hb, Int.floor_eq_iff, le_div_iff₀ hx, div_lt_iff₀ hx]
    push_cast
    constructor <;> nlinarith

/-- `β ≤ T` is determined by `q_T` and the side of `β` against `φ_T`. -/
lemma le_iff_side {x : ℚ} (hx : 0 < x) (T β : ℚ) (h0 : 0 ≤ β) (h1 : β < x) :
    β ≤ T ↔ (0 < qT T x ∨ (qT T x = 0 ∧ β ≤ phi T x)) := by
  have hq1 : (qT T x : ℚ) ≤ T / x := Int.floor_le _
  have hq2 : T / x < (qT T x : ℚ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hx] at hq1
  rw [div_lt_iff₀ hx] at hq2
  have hphi : phi T x = T - (qT T x : ℚ) * x := rfl
  constructor
  · intro h
    rcases lt_trichotomy (qT T x) 0 with hq | hq | hq
    · exfalso
      have : (qT T x : ℚ) + 1 ≤ 0 := by exact_mod_cast (by omega : qT T x + 1 ≤ 0)
      nlinarith
    · right; refine ⟨hq, ?_⟩; rw [hphi, hq]; simpa using h
    · left; exact hq
  · rintro (h | ⟨h, h'⟩)
    · have : (1 : ℚ) ≤ qT T x := by exact_mod_cast (show (1 : ℤ) ≤ qT T x by omega)
      nlinarith
    · rw [hphi, h] at h'; simpa using h'

/-- Side data of `(x, β)` against the threshold `T`. -/
def SideEq (T x₁ β₁ x₂ β₂ : ℚ) : Prop :=
  qT T x₁ = qT T x₂ ∧ (β₁ ≤ phi T x₁ ↔ β₂ ≤ phi T x₂) ∧ (β₁ < psi T x₁ ↔ β₂ < psi T x₂)

lemma floor_sub_eq_of_side {x₁ x₂ β₁ β₂ T : ℚ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (h₁ : 0 ≤ β₁ ∧ β₁ < x₁)
    (h₂ : 0 ≤ β₂ ∧ β₂ < x₂) (hs : SideEq T x₁ β₁ x₂ β₂) :
    ⌊(T - β₁) / x₁⌋ = ⌊(T - β₂) / x₂⌋ := by
  rw [floor_sub_eq hx₁ T β₁ h₁.1 h₁.2, floor_sub_eq hx₂ T β₂ h₂.1 h₂.2, hs.1]
  simp only [hs.2.1]

lemma floor_add_eq_of_side {x₁ x₂ β₁ β₂ T : ℚ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (h₁ : 0 ≤ β₁ ∧ β₁ < x₁)
    (h₂ : 0 ≤ β₂ ∧ β₂ < x₂) (hs : SideEq T x₁ β₁ x₂ β₂) :
    ⌊(T + β₁) / x₁⌋ = ⌊(T + β₂) / x₂⌋ := by
  rw [floor_add_eq hx₁ T β₁ h₁.1 h₁.2, floor_add_eq hx₂ T β₂ h₂.1 h₂.2, hs.1]
  simp only [hs.2.2]

/-- Generic labels: the interior of the label range (so the two sequences of a reflected class are
distinct). -/
def Gen (refl : Bool) (x β : ℚ) : Prop :=
  (refl = false → 0 ≤ β ∧ β < x) ∧ (refl = true → 0 < β ∧ 2 * β < x)

lemma Gen.bounds {refl : Bool} {x β : ℚ} (hx : 0 < x) (h : Gen refl x β) : 0 ≤ β ∧ β < x := by
  cases refl
  · exact h.1 rfl
  · obtain ⟨h0, h1⟩ := h.2 rfl
    exact ⟨h0.le, by linarith⟩

lemma Gen.mem_Lab {refl : Bool} {x β : ℚ} (hx : 0 < x) (h : Gen refl x β) : β ∈ Lab refl x := by
  cases refl
  · show β ∈ Set.Ico 0 x
    exact h.1 rfl
  · obtain ⟨h0, h1⟩ := h.2 rfl
    show β ∈ Set.Icc 0 (x / 2)
    exact ⟨h0.le, by linarith⟩

lemma rep_of_gen {refl : Bool} {x β : ℚ} (hx : 0 < x) (h : Gen refl x β) : rep refl x β = β :=
  rep_of_mem_Lab hx refl (h.mem_Lab hx)

/-- The window count of a generic class is a function of the side data at the two ends. -/
theorem classCount_eq_of_sides {refl : Bool} {x₁ x₂ β₁ β₂ a b : ℚ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hg₁ : Gen refl x₁ β₁) (hg₂ : Gen refl x₂ β₂) (ha : SideEq a x₁ β₁ x₂ β₂)
    (hb : SideEq b x₁ β₁ x₂ β₂) : classCount refl β₁ x₁ a b = classCount refl β₂ x₂ a b := by
  have b₁ := hg₁.bounds hx₁
  have b₂ := hg₂.bounds hx₂
  cases refl
  · rw [classCount_false hx₁, classCount_false hx₂, floor_sub_eq_of_side hx₁ hx₂ b₁ b₂ ha,
      floor_sub_eq_of_side hx₁ hx₂ b₁ b₂ hb]
  · obtain ⟨p₁, q₁⟩ := hg₁.2 rfl
    obtain ⟨p₂, q₂⟩ := hg₂.2 rfl
    rw [classCount_true hx₁ p₁ q₁, classCount_true hx₂ p₂ q₂, floor_sub_eq_of_side hx₁ hx₂ b₁ b₂ ha,
      floor_sub_eq_of_side hx₁ hx₂ b₁ b₂ hb, floor_add_eq_of_side hx₁ hx₂ b₁ b₂ ha,
      floor_add_eq_of_side hx₁ hx₂ b₁ b₂ hb]

/-! ### Start-window counts -/

/-- The number of class points `y` of the window `(a, b]` with `y ≥ −A₀`. -/
noncomputable def startCount (refl : Bool) (β x a b A0 : ℚ) : ℕ :=
  (Cls refl β x ∩ Set.Ioc a b ∩ Set.Ici (-A0)).ncard

/-- The number of class points `y` with `−A₀ ≤ y ≤ b`. -/
noncomputable def lowCount (refl : Bool) (β x b A0 : ℚ) : ℕ :=
  (Cls refl β x ∩ Set.Iic b ∩ Set.Ici (-A0)).ncard

lemma Cls1_inter_Ioc_Ici {x : ℚ} (hx : 0 < x) (β a b A0 : ℚ) :
    Cls1 β x ∩ Set.Ioc a b ∩ Set.Ici (-A0) =
      (fun k : ℤ => β + k * x) ''
        ↑(Finset.Ioc (max ⌊(a - β) / x⌋ (-⌊(A0 + β) / x⌋ - 1)) ⌊(b - β) / x⌋) := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_image, Finset.coe_Ioc, Set.mem_Ioc, Set.mem_Ici, Cls1,
    Set.mem_setOf_eq, max_lt_iff]
  constructor
  · rintro ⟨⟨⟨k, rfl⟩, h1, h2⟩, h3⟩
    refine ⟨k, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · rw [Int.floor_lt, div_lt_iff₀ hx]; linarith
    · have h5 : (-(k : ℚ)) ≤ (A0 + β) / x := by rw [le_div_iff₀ hx]; linarith
      have h6 : -k ≤ ⌊(A0 + β) / x⌋ := Int.le_floor.mpr (by exact_mod_cast h5)
      omega
    · rw [Int.le_floor, le_div_iff₀ hx]; linarith
  · rintro ⟨k, ⟨⟨h1, h3⟩, h2⟩, rfl⟩
    refine ⟨⟨⟨k, rfl⟩, ?_, ?_⟩, ?_⟩
    · rw [Int.floor_lt, div_lt_iff₀ hx] at h1; linarith
    · rw [Int.le_floor, le_div_iff₀ hx] at h2; linarith
    · have h6 : -k ≤ ⌊(A0 + β) / x⌋ := by omega
      have h7 : ((-k : ℤ) : ℚ) ≤ (A0 + β) / x := le_trans (by exact_mod_cast h6) (Int.floor_le _)
      rw [le_div_iff₀ hx] at h7
      push_cast at h7
      linarith

lemma ncard_Cls1_startCount {x : ℚ} (hx : 0 < x) (β a b A0 : ℚ) :
    (Cls1 β x ∩ Set.Ioc a b ∩ Set.Ici (-A0)).ncard =
      (⌊(b - β) / x⌋ - max ⌊(a - β) / x⌋ (-⌊(A0 + β) / x⌋ - 1)).toNat := by
  have hinj : Function.Injective (fun k : ℤ => β + k * x) := by
    intro k k' h
    have h0 : β + (k : ℚ) * x = β + (k' : ℚ) * x := h
    have h' : (k : ℚ) * x = k' * x := by linarith
    have : (k : ℚ) = k' := mul_right_cancel₀ hx.ne' h'
    exact_mod_cast this
  rw [Cls1_inter_Ioc_Ici hx, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Int.card_Ioc]

lemma startCount_false {x : ℚ} (hx : 0 < x) (β a b A0 : ℚ) :
    startCount false β x a b A0 =
      (⌊(b - β) / x⌋ - max ⌊(a - β) / x⌋ (-⌊(A0 + β) / x⌋ - 1)).toNat := by
  unfold startCount; rw [Cls_false, ncard_Cls1_startCount hx]

lemma startCount_true {x : ℚ} (hx : 0 < x) {β : ℚ} (h0 : 0 < β) (h1 : 2 * β < x) (a b A0 : ℚ) :
    startCount true β x a b A0 =
      (⌊(b - β) / x⌋ - max ⌊(a - β) / x⌋ (-⌊(A0 + β) / x⌋ - 1)).toNat +
      (⌊(b + β) / x⌋ - max ⌊(a + β) / x⌋ (-⌊(A0 - β) / x⌋ - 1)).toNat := by
  unfold startCount
  rw [Cls_true, Set.union_inter_distrib_right, Set.union_inter_distrib_right]
  have hd : Disjoint (Cls1 β x ∩ Set.Ioc a b ∩ Set.Ici (-A0))
      (Cls1 (-β) x ∩ Set.Ioc a b ∩ Set.Ici (-A0)) := by
    rw [Set.disjoint_left]
    rintro y ⟨⟨⟨k, hk⟩, _⟩, _⟩ ⟨⟨⟨k', hk'⟩, _⟩, _⟩
    exact not_int_mul_of_gen hx h0 h1 (k' - k) (by push_cast; linarith)
  have fin1 : ∀ γ, (Cls1 γ x ∩ Set.Ioc a b ∩ Set.Ici (-A0)).Finite := fun γ => by
    rw [Cls1_inter_Ioc_Ici hx]; exact (Finset.finite_toSet _).image _
  rw [Set.ncard_union_eq hd (fin1 _) (fin1 _), ncard_Cls1_startCount hx, ncard_Cls1_startCount hx]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]

lemma startCount_eq_of_sides {refl : Bool} {x₁ x₂ β₁ β₂ a b A0 : ℚ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hg₁ : Gen refl x₁ β₁) (hg₂ : Gen refl x₂ β₂) (ha : SideEq a x₁ β₁ x₂ β₂)
    (hb : SideEq b x₁ β₁ x₂ β₂) (hA : SideEq A0 x₁ β₁ x₂ β₂) :
    startCount refl β₁ x₁ a b A0 = startCount refl β₂ x₂ a b A0 := by
  have b₁ := hg₁.bounds hx₁
  have b₂ := hg₂.bounds hx₂
  cases refl
  · rw [startCount_false hx₁, startCount_false hx₂, floor_sub_eq_of_side hx₁ hx₂ b₁ b₂ ha,
      floor_sub_eq_of_side hx₁ hx₂ b₁ b₂ hb, floor_add_eq_of_side hx₁ hx₂ b₁ b₂ hA]
  · obtain ⟨p₁, q₁⟩ := hg₁.2 rfl
    obtain ⟨p₂, q₂⟩ := hg₂.2 rfl
    rw [startCount_true hx₁ p₁ q₁, startCount_true hx₂ p₂ q₂, floor_sub_eq_of_side hx₁ hx₂ b₁ b₂ ha,
      floor_sub_eq_of_side hx₁ hx₂ b₁ b₂ hb, floor_add_eq_of_side hx₁ hx₂ b₁ b₂ ha,
      floor_add_eq_of_side hx₁ hx₂ b₁ b₂ hb, floor_add_eq_of_side hx₁ hx₂ b₁ b₂ hA,
      floor_sub_eq_of_side hx₁ hx₂ b₁ b₂ hA]

lemma Cls1_inter_Iic_Ici {x : ℚ} (hx : 0 < x) (β b A0 : ℚ) :
    Cls1 β x ∩ Set.Iic b ∩ Set.Ici (-A0) =
      (fun k : ℤ => β + k * x) '' ↑(Finset.Ioc (-⌊(A0 + β) / x⌋ - 1) ⌊(b - β) / x⌋) := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_image, Finset.coe_Ioc, Set.mem_Ioc, Set.mem_Ici,
    Set.mem_Iic, Cls1, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨⟨k, rfl⟩, h2⟩, h3⟩
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · have h5 : (-(k : ℚ)) ≤ (A0 + β) / x := by rw [le_div_iff₀ hx]; linarith
      have h6 : -k ≤ ⌊(A0 + β) / x⌋ := Int.le_floor.mpr (by exact_mod_cast h5)
      omega
    · rw [Int.le_floor, le_div_iff₀ hx]; linarith
  · rintro ⟨k, ⟨h3, h2⟩, rfl⟩
    refine ⟨⟨⟨k, rfl⟩, ?_⟩, ?_⟩
    · rw [Int.le_floor, le_div_iff₀ hx] at h2; linarith
    · have h6 : -k ≤ ⌊(A0 + β) / x⌋ := by omega
      have h7 : ((-k : ℤ) : ℚ) ≤ (A0 + β) / x := le_trans (by exact_mod_cast h6) (Int.floor_le _)
      rw [le_div_iff₀ hx] at h7
      push_cast at h7
      linarith

lemma ncard_Cls1_lowCount {x : ℚ} (hx : 0 < x) (β b A0 : ℚ) :
    (Cls1 β x ∩ Set.Iic b ∩ Set.Ici (-A0)).ncard =
      (⌊(b - β) / x⌋ - (-⌊(A0 + β) / x⌋ - 1)).toNat := by
  have hinj : Function.Injective (fun k : ℤ => β + k * x) := by
    intro k k' h
    have h0 : β + (k : ℚ) * x = β + (k' : ℚ) * x := h
    have h' : (k : ℚ) * x = k' * x := by linarith
    have : (k : ℚ) = k' := mul_right_cancel₀ hx.ne' h'
    exact_mod_cast this
  rw [Cls1_inter_Iic_Ici hx, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Int.card_Ioc]

lemma lowCount_false {x : ℚ} (hx : 0 < x) (β b A0 : ℚ) :
    lowCount false β x b A0 = (⌊(b - β) / x⌋ - (-⌊(A0 + β) / x⌋ - 1)).toNat := by
  unfold lowCount; rw [Cls_false, ncard_Cls1_lowCount hx]

lemma lowCount_true {x : ℚ} (hx : 0 < x) {β : ℚ} (h0 : 0 < β) (h1 : 2 * β < x) (b A0 : ℚ) :
    lowCount true β x b A0 =
      (⌊(b - β) / x⌋ - (-⌊(A0 + β) / x⌋ - 1)).toNat +
      (⌊(b + β) / x⌋ - (-⌊(A0 - β) / x⌋ - 1)).toNat := by
  unfold lowCount
  rw [Cls_true, Set.union_inter_distrib_right, Set.union_inter_distrib_right]
  have hd : Disjoint (Cls1 β x ∩ Set.Iic b ∩ Set.Ici (-A0))
      (Cls1 (-β) x ∩ Set.Iic b ∩ Set.Ici (-A0)) := by
    rw [Set.disjoint_left]
    rintro y ⟨⟨⟨k, hk⟩, _⟩, _⟩ ⟨⟨⟨k', hk'⟩, _⟩, _⟩
    exact not_int_mul_of_gen hx h0 h1 (k' - k) (by push_cast; linarith)
  have fin1 : ∀ γ, (Cls1 γ x ∩ Set.Iic b ∩ Set.Ici (-A0)).Finite := fun γ => by
    rw [Cls1_inter_Iic_Ici hx]; exact (Finset.finite_toSet _).image _
  rw [Set.ncard_union_eq hd (fin1 _) (fin1 _), ncard_Cls1_lowCount hx, ncard_Cls1_lowCount hx]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]

lemma lowCount_eq_of_sides {refl : Bool} {x₁ x₂ β₁ β₂ b A0 : ℚ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hg₁ : Gen refl x₁ β₁) (hg₂ : Gen refl x₂ β₂)
    (hb : SideEq b x₁ β₁ x₂ β₂) (hA : SideEq A0 x₁ β₁ x₂ β₂) :
    lowCount refl β₁ x₁ b A0 = lowCount refl β₂ x₂ b A0 := by
  have b₁ := hg₁.bounds hx₁
  have b₂ := hg₂.bounds hx₂
  cases refl
  · rw [lowCount_false hx₁, lowCount_false hx₂, floor_sub_eq_of_side hx₁ hx₂ b₁ b₂ hb,
      floor_add_eq_of_side hx₁ hx₂ b₁ b₂ hA]
  · obtain ⟨p₁, q₁⟩ := hg₁.2 rfl
    obtain ⟨p₂, q₂⟩ := hg₂.2 rfl
    rw [lowCount_true hx₁ p₁ q₁, lowCount_true hx₂ p₂ q₂, floor_sub_eq_of_side hx₁ hx₂ b₁ b₂ hb,
      floor_add_eq_of_side hx₁ hx₂ b₁ b₂ hb, floor_add_eq_of_side hx₁ hx₂ b₁ b₂ hA,
      floor_sub_eq_of_side hx₁ hx₂ b₁ b₂ hA]

/-- For a generic class with `0 < β < x` the side data against `0` is fixed. -/
lemma sideEq_zero {x₁ x₂ β₁ β₂ : ℚ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (h₁ : 0 < β₁ ∧ β₁ < x₁)
    (h₂ : 0 < β₂ ∧ β₂ < x₂) : SideEq 0 x₁ β₁ x₂ β₂ := by
  have e : ∀ x : ℚ, 0 < x → qT 0 x = 0 ∧ phi 0 x = 0 ∧ psi 0 x = x := by
    intro x hx
    have h1 : qT 0 x = 0 := by simp [qT]
    have h2 : phi 0 x = 0 := by simp [phi, h1]
    exact ⟨h1, h2, by simp [psi, h2]⟩
  obtain ⟨a1, a2, a3⟩ := e x₁ hx₁
  obtain ⟨b1, b2, b3⟩ := e x₂ hx₂
  refine ⟨by rw [a1, b1], ?_, ?_⟩
  · rw [a2, b2]; constructor <;> intro h <;> linarith [h₁.1, h₂.1]
  · rw [a3, b3]; constructor <;> intro _ <;> linarith [h₁.2, h₂.2]

/-! ### The local datum δ(C) of a class -/

/-- One order window `(lo, hi]` of the family: the zero and pole orders of the profile on it, the
number of class nodes in it, and the sum of the coefficients of those nodes. -/
structure Win where
  lo : ℚ
  hi : ℚ
  zero : ℤ
  pole : ℤ
  cnt : ℕ
  csum : ℚ

/-- The local datum δ(C) of a p-class of a node family (§3 R1): node counts in every order window
(with the window orders), the order at the base point `β`, whether the first node is a pole in the first
period, the dead flag of a started sum, the first-digit sum of the jet row, and the jet order. -/
structure NodeDatum where
  J : ℕ
  wins : List Win
  baseOrder : ℤ
  firstPole : Bool
  dead : Bool
  cext : ℚ
  /-- The start window: for each window of `wins` (same order), the number of class nodes of it with
  `y ≥ −A₀` (`0` if the family has no start).  A pole `y₀` of a started class has window the class nodes
  `y` with `−A₀ ≤ y < y₀` (in family coordinates), so the windows below `y₀` are read from here. -/
  startCnts : List ℕ := []
  /-- The region below the lowest order threshold `T_min`: the number of class nodes `y` with
  `−A₀ ≤ y ≤ T_min` (regular points; `0` if there is no start or no threshold). -/
  startLow : ℕ := 0
  /-- Reflected families: the number of class nodes in `(0, T_min]` when `T_min ≥ 0`, and the number of
  class nodes in `(T_min, 0]` when the least threshold is a negative start (so that the level count at a
  positive threshold has the parity of `lowCnt` plus the window counts); `0` for a one-sided family or
  if there is no threshold. -/
  lowCnt : ℕ := 0
  /-- Reflected families: the parity type of the start threshold.  For a start `A₀ ≥ 0` it is
  `⌊(A₀ + β)/x⌋ − ⌊(A₀ − β)/x⌋ ∈ {0, 1}` (`1`: even level count at `A₀`, i.e. `D₋ = D₊ + 1`; `0`: odd
  count, `D₋ = D₊`; for `A₀ < 0` it is the same difference at `|A₀|`, so the plain difference is the
  type for every sign of `A₀`); without a start the sum begins at `k₀ = 0` and the value is `1`.
  `none` in a default datum. -/
  startPar : Option ℕ := none
  /-- One-sided families: the lattice index of the first listed node relative to the label `b`: the
  listed nodes (`orderList`, the class nodes inside the order windows) are `b + (lead + k) x`,
  `lead = ⌊(T_min − b)/x⌋ + 1`; `0` if the list is empty or the family is reflected. -/
  lead : ℤ := 0

/-- A window without its coefficient sum: the combinatorial part of the datum. -/
def Win.shape (w : Win) : Win := { w with csum := 0 }

/-- The combinatorial part of a datum (everything except the coefficient sums). -/
def NodeDatum.shape (d : NodeDatum) : NodeDatum := { d with wins := d.wins.map Win.shape }

lemma NodeDatum.shape_eq_of {d d' : NodeDatum} (hJ : d.J = d'.J)
    (hw : d.wins.map Win.shape = d'.wins.map Win.shape) (hb : d.baseOrder = d'.baseOrder)
    (hf : d.firstPole = d'.firstPole) (hd : d.dead = d'.dead) (hc : d.cext = d'.cext)
    (hsc : d.startCnts = d'.startCnts) (hsl : d.startLow = d'.startLow) (hlc : d.lowCnt = d'.lowCnt)
    (hsp : d.startPar = d'.startPar) (hld : d.lead = d'.lead) :
    d.shape = d'.shape := by
  cases d; cases d'
  simp_all [NodeDatum.shape]

/-- The ordered list of node orders of the class (nodes in increasing position, windows in increasing
position). -/
def NodeDatum.orderList (d : NodeDatum) : List ℤ :=
  d.wins.flatMap fun w => List.replicate w.cnt (w.zero - w.pole)

/-- The net order `Σ_nodes o(node)` of the class. -/
def NodeDatum.netOrder (d : NodeDatum) : ℤ := (d.wins.map fun w => (w.zero - w.pole) * (w.cnt : ℤ)).sum

/-- The number of nodes of the class that are poles (the pole slots). -/
def NodeDatum.poleSlots (d : NodeDatum) : ℕ := (d.wins.map fun w => if 0 < w.pole then w.cnt else 0).sum

/-- The total pole order `Σ_nodes (pole order)` of the class. -/
def NodeDatum.poleOrder (d : NodeDatum) : ℤ := (d.wins.map fun w => w.pole * (w.cnt : ℤ)).sum

/-- The total zero order `Σ_nodes (zero order)` of the class. -/
def NodeDatum.zeroOrder (d : NodeDatum) : ℤ := (d.wins.map fun w => w.zero * (w.cnt : ℤ)).sum

lemma sum_flatMap_replicate (l : List Win) :
    (l.flatMap fun w => List.replicate w.cnt (w.zero - w.pole)).sum =
      (l.map fun w => (w.zero - w.pole) * (w.cnt : ℤ)).sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.flatMap_cons, List.sum_append, ih, List.sum_replicate, List.map_cons,
      List.sum_cons, nsmul_eq_mul]
    ring

lemma NodeDatum.netOrder_eq_sum (d : NodeDatum) : d.netOrder = d.orderList.sum :=
  (sum_flatMap_replicate d.wins).symm

lemma NodeDatum.netOrder_eq (d : NodeDatum) : d.netOrder = d.zeroOrder - d.poleOrder := by
  unfold netOrder zeroOrder poleOrder
  induction d.wins with
  | nil => simp
  | cons w l ih => simp only [List.map_cons, List.sum_cons, ih]; first | done | ring

namespace NodeFamily

/-- The effective first-period offset: `c'` if positive, else `1`. -/
def cp (F : NodeFamily) : ℚ := if 0 < F.coset then F.coset else 1

/-- The coefficient of the point at position `y` at scale `n`: `z^j · χ(j mod q)`, `j = ⌊n y⌋`. -/
noncomputable def coeffAt (F : NodeFamily) (n : ℕ) (y : ℚ) : ℚ :=
  (match F.twist.bind Coef.val? with
    | some z => z ^ (⌊(n : ℚ) * y⌋)
    | none => 1) *
  (match F.character with
    | some c => c.value ((⌊(n : ℚ) * y⌋ % (c.modulus : ℤ)).toNat)
    | none => 1)

/-- The window ending at the threshold `b`: `(a, b]` with `a` the largest threshold below `b`
(none if `b` is the least threshold). -/
noncomputable def windowOf (F : NodeFamily) (b : ℚ) : Option (ℚ × ℚ) :=
  if h : (F.thresholdSet.filter (· < b)).Nonempty then
    some ((F.thresholdSet.filter (· < b)).max' h, b)
  else none

/-- The elementary order windows `(a, b]`: consecutive thresholds, in increasing position. -/
noncomputable def windowEnds (F : NodeFamily) : List (ℚ × ℚ) :=
  (F.thresholdSet.sort (· ≤ ·)).filterMap F.windowOf

lemma windowOf_spec {F : NodeFamily} {b : ℚ} {w : ℚ × ℚ} (hb : b ∈ F.thresholdSet)
    (hw : F.windowOf b = some w) :
    w.2 = b ∧ w.1 < w.2 ∧ w.1 ∈ F.thresholdSet ∧ w.2 ∈ F.thresholdSet ∧
      ∀ t ∈ F.thresholdSet, ¬ (w.1 < t ∧ t < w.2) := by
  unfold windowOf at hw
  by_cases hne : (F.thresholdSet.filter (· < b)).Nonempty
  · rw [dif_pos hne] at hw
    have hw' := Option.some.inj hw
    subst hw'
    have hm := Finset.max'_mem _ hne
    rw [Finset.mem_filter] at hm
    refine ⟨rfl, hm.2, hm.1, hb, ?_⟩
    rintro t ht ⟨h1, h2⟩
    have : t ∈ F.thresholdSet.filter (· < b) := Finset.mem_filter.mpr ⟨ht, h2⟩
    exact absurd (Finset.le_max' _ t this) (not_le.mpr h1)
  · rw [dif_neg hne] at hw
    exact absurd hw (by simp)

lemma mem_windowEnds {F : NodeFamily} {w : ℚ × ℚ} (h : w ∈ F.windowEnds) :
    w.1 < w.2 ∧ w.1 ∈ F.thresholdSet ∧ w.2 ∈ F.thresholdSet ∧
      ∀ t ∈ F.thresholdSet, ¬ (w.1 < t ∧ t < w.2) := by
  unfold windowEnds at h
  rw [List.mem_filterMap] at h
  obtain ⟨b, hb, hw⟩ := h
  rw [Finset.mem_sort] at hb
  obtain ⟨_, h2, h3, h4, h5⟩ := windowOf_spec hb hw
  exact ⟨h2, h3, h4, h5⟩

/-- On an elementary window the profile is the recorded window order. -/
lemma profile_eq_of_mem_windowEnds {F : NodeFamily} {w : ℚ × ℚ} (h : w ∈ F.windowEnds) {y : ℚ}
    (h1 : w.1 < y) (h2 : y ≤ w.2) : F.profile y = F.zprof w.2 - F.pprof w.2 := by
  have := (mem_windowEnds h).2.2.2
  exact F.profile_const_on_window h1 h2 this

/-- The window datum of the class through `β` (generic label). -/
noncomputable def win (F : NodeFamily) (n : ℕ) (x β a b : ℚ) : Win :=
  { lo := a, hi := b, zero := F.zprof b, pole := F.pprof b,
    cnt := classCount F.reflection β x a b,
    csum := ∑ᶠ y ∈ Cls F.reflection β x ∩ Set.Ioc a b, F.coeffAt n y }

/-- The first-digit sum of the jet row (J1): `Σ_f o_f Σ_{m ≠ 0, β + m x ∈ (lo_f, hi_f]} 1/m`
(one-sided families; `0` for a reflected family). -/
noncomputable def cext (F : NodeFamily) (x β : ℚ) : ℚ :=
  if F.reflection then 0 else
    (F.segments.map fun s => (s.order : ℚ) *
      ∑ m ∈ (Finset.Ioc ⌊(s.lo - β) / x⌋ ⌊(s.hi - β) / x⌋).filter (· ≠ 0), (1 : ℚ) / (m : ℚ)).sum

end NodeFamily

/-- The segment `s` has no class node `y` with `y + A₀ ≥ x`: the class has no node in it, or its
largest node `β + k x` (`k = ⌊(hi - β)/x⌋`) satisfies `β + k x + A₀ < x`. -/
def deadSeg (x β A0 : ℚ) (s : Segment) : Prop :=
  ⌊(s.hi - β) / x⌋ - ⌊(s.lo - β) / x⌋ ≤ 0 ∨ ⌊(A0 + β) / x⌋ + ⌊(s.hi - β) / x⌋ < 1

namespace NodeFamily

/-- A started sum is dead on the class when every pole node `y` satisfies `y + A₀ < x` (L5). -/
def DeadProp (F : NodeFamily) (x β : ℚ) : Prop :=
  ∃ A0, F.start = some A0 ∧ ∀ s ∈ F.segments, s.order < 0 →
    deadSeg x β A0 s ∧ (F.reflection = true → deadSeg x (-β) A0 s)

open Classical in
/-- The dead flag of the class. -/
noncomputable def dead (F : NodeFamily) (x β : ℚ) : Bool := decide (F.DeadProp x β)

/-- The least order threshold (`0` if there is none). -/
noncomputable def tmin (F : NodeFamily) : ℚ :=
  if h : F.thresholdSet.Nonempty then F.thresholdSet.min' h else 0

lemma tmin_mem (F : NodeFamily) (h : F.thresholdSet.Nonempty) : F.tmin ∈ F.thresholdSet := by
  unfold tmin; rw [dif_pos h]; exact Finset.min'_mem _ _

/-- The start-window count of the window `w` for the class of label `b`: the class nodes of `w` with
`y ≥ −A₀` (`0` if there is no start). -/
noncomputable def startCnt (F : NodeFamily) (x b : ℚ) (w : ℚ × ℚ) : ℕ :=
  match F.start with
  | some A0 => startCount F.reflection b x w.1 w.2 A0
  | none => 0

/-- The class nodes `y` with `−A₀ ≤ y ≤ T_min` (the regular points below every threshold). -/
noncomputable def startLowCnt (F : NodeFamily) (x b : ℚ) : ℕ :=
  match F.start with
  | some A0 => if F.thresholdSet.Nonempty then lowCount F.reflection b x F.tmin A0 else 0
  | none => 0

/-- Reflected families: the class nodes in `(0, T_min]` when `T_min ≥ 0`.  When the least threshold is
a negative start (`T_min = A₀ < 0`), the windows from `T_min` also count the nodes of `(T_min, 0]`, and
this is the number `lowCnt` records: the level count at a positive threshold `T` is then
`(count of the windows up to T) − lowCnt`, which has the parity of their sum. -/
noncomputable def lowPosCnt (F : NodeFamily) (x b : ℚ) : ℕ :=
  if F.reflection = true ∧ F.thresholdSet.Nonempty then
    (if 0 ≤ F.tmin then classCount true b x 0 F.tmin else classCount true b x F.tmin 0)
  else 0

/-- The parity type of the start threshold of the class with label `b` (see `NodeDatum.startPar`). -/
noncomputable def startParOf (F : NodeFamily) (x b : ℚ) : Option ℕ :=
  match F.start with
  | some A0 => some (⌊(A0 + b) / x⌋ - ⌊(A0 - b) / x⌋).toNat
  | none => some 1

open Classical in
/-- The lattice index of the first listed node of a one-sided class (see `NodeDatum.lead`). -/
noncomputable def leadOf (F : NodeFamily) (x b : ℚ) : ℤ :=
  if F.reflection = true then 0
  else if ∃ w ∈ F.windowEnds, 0 < classCount false b x w.1 w.2 then ⌊(F.tmin - b) / x⌋ + 1 else 0

/-- The datum of the class with label `b`. -/
noncomputable def datumAt (F : NodeFamily) (n : ℕ) (x b : ℚ) : NodeDatum :=
  { J := F.J
    wins := F.windowEnds.map fun w => F.win n x b w.1 w.2
    baseOrder := F.profile b
    firstPole := decide (0 < F.pprof b ∧ b < F.cp * x)
    dead := F.dead x b
    cext := F.cext x b
    startCnts := F.windowEnds.map fun w => F.startCnt x b w
    startLow := F.startLowCnt x b
    lowCnt := F.lowPosCnt x b
    startPar := F.startParOf x b
    lead := F.leadOf x b }

/-- The local datum `δ(C)` of the class of `β` at modulus `x` and scale `n`. -/
noncomputable def datum (F : NodeFamily) (n : ℕ) (x β : ℚ) : NodeDatum :=
  F.datumAt n x (rep F.reflection x β)

/-- `δ` depends only on the class: classes with the same points have the same datum. -/
theorem datum_congr (F : NodeFamily) (n : ℕ) {x : ℚ} (hx : 0 < x) {β β' : ℚ}
    (h : Cls F.reflection β x = Cls F.reflection β' x) : F.datum n x β = F.datum n x β' := by
  unfold datum; rw [rep_eq_of_Cls_eq hx F.reflection h]

theorem datum_shift (F : NodeFamily) (n : ℕ) {x : ℚ} (hx : 0 < x) (β : ℚ) (k : ℤ) :
    F.datum n x (β + k * x) = F.datum n x β := by
  unfold datum; rw [rep_shift hx]

theorem datum_neg (F : NodeFamily) (n : ℕ) {x : ℚ} (hx : 0 < x) (hr : F.reflection = true) (β : ℚ) :
    F.datum n x (-β) = F.datum n x β := by
  unfold datum; rw [hr, rep_neg hx]

/-- Distinct labels are distinct classes, and every point of the family lies in exactly one. -/
theorem support_partition (F : NodeFamily) {x : ℚ} (hx : 0 < x) :
    F.support = ⋃ β ∈ Lab F.reflection x, (F.support ∩ Cls F.reflection β x) :=
  eq_iUnion_inter hx F.reflection F.support

end NodeFamily

/-! ### Constancy of δ on a structural cell -/

/-- The side data of `(x₁, β₁)` and `(x₂, β₂)` against every threshold (and the first-period offset)
agree: the two points lie in the same structural cell. -/
structure SameCell (F : NodeFamily) (x₁ β₁ x₂ β₂ : ℚ) : Prop where
  thr : ∀ T ∈ F.thresholdSet, SideEq T x₁ β₁ x₂ β₂
  cp : β₁ < F.cp * x₁ ↔ β₂ < F.cp * x₂

lemma NodeFamily.profile_eq_of_le_iff (F : NodeFamily) {β₁ β₂ : ℚ}
    (h : ∀ T ∈ F.thresholdSet, (β₁ ≤ T ↔ β₂ ≤ T)) :
    F.zprof β₁ = F.zprof β₂ ∧ F.pprof β₁ = F.pprof β₂ := by
  have key : ∀ s ∈ F.segments, (s.lo < β₁ ∧ β₁ ≤ s.hi) ↔ (s.lo < β₂ ∧ β₂ ≤ s.hi) := by
    intro s hs
    have h1 := h _ (F.lo_mem_thresholdSet hs)
    have h2 := h _ (F.hi_mem_thresholdSet hs)
    have h1' : s.lo < β₁ ↔ s.lo < β₂ := by simpa only [not_le] using not_congr h1
    exact and_congr h1' h2
  constructor
  · unfold NodeFamily.zprof
    congr 1
    apply List.map_congr_left
    intro s hs
    simp only [key s hs]
  · unfold NodeFamily.pprof
    congr 1
    apply List.map_congr_left
    intro s hs
    simp only [key s hs]

/-- The jet first-digit sum depends only on the floors at the segment ends. -/
lemma NodeFamily.cext_eq_of_cell (F : NodeFamily) {x₁ x₂ β₁ β₂ : ℚ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hg₁ : Gen F.reflection x₁ β₁) (hg₂ : Gen F.reflection x₂ β₂) (hc : SameCell F x₁ β₁ x₂ β₂) :
    F.cext x₁ β₁ = F.cext x₂ β₂ := by
  unfold NodeFamily.cext
  by_cases hr : F.reflection = true
  · simp [hr]
  · rw [if_neg hr, if_neg hr]
    congr 1
    apply List.map_congr_left
    intro s hs
    rw [floor_sub_eq_of_side hx₁ hx₂ (hg₁.bounds hx₁) (hg₂.bounds hx₂)
        (hc.thr _ (F.lo_mem_thresholdSet hs)),
      floor_sub_eq_of_side hx₁ hx₂ (hg₁.bounds hx₁) (hg₂.bounds hx₂)
        (hc.thr _ (F.hi_mem_thresholdSet hs))]

/-- The dead flag depends only on the cell. -/
lemma NodeFamily.dead_eq_of_cell (F : NodeFamily) {x₁ x₂ β₁ β₂ : ℚ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hg₁ : Gen F.reflection x₁ β₁) (hg₂ : Gen F.reflection x₂ β₂) (hc : SameCell F x₁ β₁ x₂ β₂) :
    F.dead x₁ β₁ = F.dead x₂ β₂ := by
  have b₁ := hg₁.bounds hx₁
  have b₂ := hg₂.bounds hx₂
  unfold NodeFamily.dead
  rw [decide_eq_decide]
  have key : ∀ A0, F.start = some A0 →
      ((∀ s ∈ F.segments, s.order < 0 →
        deadSeg x₁ β₁ A0 s ∧ (F.reflection = true → deadSeg x₁ (-β₁) A0 s)) ↔
       (∀ s ∈ F.segments, s.order < 0 →
        deadSeg x₂ β₂ A0 s ∧ (F.reflection = true → deadSeg x₂ (-β₂) A0 s))) := by
    intro A0 hs
    have hA : A0 ∈ F.thresholdSet := by
      unfold NodeFamily.thresholdSet
      refine Finset.mem_union_right _ ?_
      simp [hs]
    have e1 : ∀ s ∈ F.segments, deadSeg x₁ β₁ A0 s ↔ deadSeg x₂ β₂ A0 s := by
      intro s hs'
      unfold deadSeg
      rw [floor_sub_eq_of_side hx₁ hx₂ b₁ b₂ (hc.thr _ (F.lo_mem_thresholdSet hs')),
        floor_sub_eq_of_side hx₁ hx₂ b₁ b₂ (hc.thr _ (F.hi_mem_thresholdSet hs')),
        floor_add_eq_of_side hx₁ hx₂ b₁ b₂ (hc.thr _ hA)]
    have e2 : ∀ s ∈ F.segments, deadSeg x₁ (-β₁) A0 s ↔ deadSeg x₂ (-β₂) A0 s := by
      intro s hs'
      unfold deadSeg
      simp only [sub_neg_eq_add, ← sub_eq_add_neg]
      rw [floor_add_eq_of_side hx₁ hx₂ b₁ b₂ (hc.thr _ (F.lo_mem_thresholdSet hs')),
        floor_add_eq_of_side hx₁ hx₂ b₁ b₂ (hc.thr _ (F.hi_mem_thresholdSet hs')),
        floor_sub_eq_of_side hx₁ hx₂ b₁ b₂ (hc.thr _ hA)]
    constructor
    · intro h s hs' hneg
      exact ⟨(e1 s hs').mp (h s hs' hneg).1, fun hr => (e2 s hs').mp ((h s hs' hneg).2 hr)⟩
    · intro h s hs' hneg
      exact ⟨(e1 s hs').mpr (h s hs' hneg).1, fun hr => (e2 s hs').mpr ((h s hs' hneg).2 hr)⟩
  constructor
  · rintro ⟨A0, hs, h⟩; exact ⟨A0, hs, (key A0 hs).mp h⟩
  · rintro ⟨A0, hs, h⟩; exact ⟨A0, hs, (key A0 hs).mpr h⟩

/-- `δ(C)` (without the coefficient sums) is constant on a structural cell. -/
theorem NodeFamily.datumAt_shape_eq (F : NodeFamily) {n₁ n₂ : ℕ} {x₁ x₂ β₁ β₂ : ℚ} (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) (hg₁ : Gen F.reflection x₁ β₁) (hg₂ : Gen F.reflection x₂ β₂)
    (hc : SameCell F x₁ β₁ x₂ β₂) :
    (F.datumAt n₁ x₁ β₁).shape = (F.datumAt n₂ x₂ β₂).shape := by
  have b₁ := hg₁.bounds hx₁
  have b₂ := hg₂.bounds hx₂
  have hle : ∀ T ∈ F.thresholdSet, (β₁ ≤ T ↔ β₂ ≤ T) := by
    intro T hT
    have h := hc.thr T hT
    rw [le_iff_side hx₁ T β₁ b₁.1 b₁.2, le_iff_side hx₂ T β₂ b₂.1 b₂.2, h.1, h.2.1]
  obtain ⟨hz, hp⟩ := F.profile_eq_of_le_iff hle
  have hwins : (F.windowEnds.map fun w => F.win n₁ x₁ β₁ w.1 w.2).map Win.shape =
      (F.windowEnds.map fun w => F.win n₂ x₂ β₂ w.1 w.2).map Win.shape := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro w hw
    obtain ⟨_, hw1, hw2, _⟩ := NodeFamily.mem_windowEnds hw
    have hcnt := classCount_eq_of_sides hx₁ hx₂ hg₁ hg₂ (hc.thr _ hw1) (hc.thr _ hw2)
    show (⟨w.1, w.2, F.zprof w.2, F.pprof w.2, classCount F.reflection β₁ x₁ w.1 w.2, 0⟩ : Win) =
      ⟨w.1, w.2, F.zprof w.2, F.pprof w.2, classCount F.reflection β₂ x₂ w.1 w.2, 0⟩
    rw [hcnt]
  have hprof : F.profile β₁ = F.profile β₂ := by unfold NodeFamily.profile; rw [hz, hp]
  have hfp : decide (0 < F.pprof β₁ ∧ β₁ < F.cp * x₁) = decide (0 < F.pprof β₂ ∧ β₂ < F.cp * x₂) :=
    decide_eq_decide.mpr (and_congr (by rw [hp]) hc.cp)
  have hAmem : ∀ A0, F.start = some A0 → A0 ∈ F.thresholdSet := by
    intro A0 hs
    unfold NodeFamily.thresholdSet
    exact Finset.mem_union_right _ (by simp [hs])
  refine NodeDatum.shape_eq_of rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hwins
  · exact hprof
  · exact hfp
  · exact F.dead_eq_of_cell hx₁ hx₂ hg₁ hg₂ hc
  · exact F.cext_eq_of_cell hx₁ hx₂ hg₁ hg₂ hc
  · show (F.windowEnds.map fun w => F.startCnt x₁ β₁ w) = F.windowEnds.map fun w => F.startCnt x₂ β₂ w
    apply List.map_congr_left
    intro w hw
    obtain ⟨_, hw1, hw2, _⟩ := NodeFamily.mem_windowEnds hw
    unfold NodeFamily.startCnt
    cases hs : F.start with
    | none => rfl
    | some A0 =>
      exact startCount_eq_of_sides hx₁ hx₂ hg₁ hg₂ (hc.thr _ hw1) (hc.thr _ hw2)
        (hc.thr _ (hAmem A0 hs))
  · show F.startLowCnt x₁ β₁ = F.startLowCnt x₂ β₂
    unfold NodeFamily.startLowCnt
    cases hs : F.start with
    | none => rfl
    | some A0 =>
      by_cases hne : F.thresholdSet.Nonempty
      · simp only [if_pos hne]
        exact lowCount_eq_of_sides hx₁ hx₂ hg₁ hg₂ (hc.thr _ (F.tmin_mem hne))
          (hc.thr _ (hAmem A0 hs))
      · simp only [if_neg hne]
  · show F.lowPosCnt x₁ β₁ = F.lowPosCnt x₂ β₂
    unfold NodeFamily.lowPosCnt
    by_cases hcond : F.reflection = true ∧ F.thresholdSet.Nonempty
    · rw [if_pos hcond, if_pos hcond]
      have g1 := hg₁.2 hcond.1
      have g2 := hg₂.2 hcond.1
      have hr := hcond.1
      rw [hr] at hg₁ hg₂
      have hz := sideEq_zero hx₁ hx₂ ⟨g1.1, by linarith [g1.1, g1.2]⟩ ⟨g2.1, by linarith [g2.1, g2.2]⟩
      by_cases h0 : 0 ≤ F.tmin
      · rw [if_pos h0, if_pos h0]
        exact classCount_eq_of_sides hx₁ hx₂ hg₁ hg₂ hz (hc.thr _ (F.tmin_mem hcond.2))
      · rw [if_neg h0, if_neg h0]
        exact classCount_eq_of_sides hx₁ hx₂ hg₁ hg₂ (hc.thr _ (F.tmin_mem hcond.2)) hz
    · rw [if_neg hcond, if_neg hcond]

  · show F.startParOf x₁ β₁ = F.startParOf x₂ β₂
    unfold NodeFamily.startParOf
    cases hs : F.start with
    | none => rfl
    | some A0 =>
      have h1 := floor_add_eq_of_side hx₁ hx₂ (hg₁.bounds hx₁) (hg₂.bounds hx₂) (hc.thr _ (hAmem A0 hs))
      have h2 := floor_sub_eq_of_side hx₁ hx₂ (hg₁.bounds hx₁) (hg₂.bounds hx₂) (hc.thr _ (hAmem A0 hs))
      simp only [h1, h2]

  · show F.leadOf x₁ β₁ = F.leadOf x₂ β₂
    unfold NodeFamily.leadOf
    by_cases hr : F.reflection = true
    · simp [hr]
    · have hf : F.reflection = false := by simpa using hr
      rw [if_neg hr, if_neg hr]
      have hg₁' := hg₁
      have hg₂' := hg₂
      rw [hf] at hg₁' hg₂'
      have hiff : (∃ w ∈ F.windowEnds, 0 < classCount false β₁ x₁ w.1 w.2) ↔
          (∃ w ∈ F.windowEnds, 0 < classCount false β₂ x₂ w.1 w.2) := by
        constructor
        · rintro ⟨w, hw, h⟩
          obtain ⟨_, h1, h2, _⟩ := NodeFamily.mem_windowEnds hw
          exact ⟨w, hw, by
            rwa [← classCount_eq_of_sides hx₁ hx₂ hg₁' hg₂' (hc.thr _ h1) (hc.thr _ h2)]⟩
        · rintro ⟨w, hw, h⟩
          obtain ⟨_, h1, h2, _⟩ := NodeFamily.mem_windowEnds hw
          exact ⟨w, hw, by
            rwa [classCount_eq_of_sides hx₁ hx₂ hg₁' hg₂' (hc.thr _ h1) (hc.thr _ h2)]⟩
      by_cases hex : ∃ w ∈ F.windowEnds, 0 < classCount false β₁ x₁ w.1 w.2
      · rw [if_pos hex, if_pos (hiff.1 hex)]
        obtain ⟨w, hw, _⟩ := hex
        have hne : F.thresholdSet.Nonempty := ⟨w.1, (NodeFamily.mem_windowEnds hw).2.1⟩
        rw [floor_sub_eq_of_side hx₁ hx₂ (hg₁.bounds hx₁) (hg₂.bounds hx₂)
          (hc.thr _ (F.tmin_mem hne))]
      · rw [if_neg hex, if_neg (fun h => hex (hiff.2 h))]

/-- Corollary for the datum of the classes through generic labels. -/
theorem NodeFamily.datum_shape_eq (F : NodeFamily) {n₁ n₂ : ℕ} {x₁ x₂ β₁ β₂ : ℚ} (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) (hg₁ : Gen F.reflection x₁ β₁) (hg₂ : Gen F.reflection x₂ β₂)
    (hc : SameCell F x₁ β₁ x₂ β₂) :
    (F.datum n₁ x₁ β₁).shape = (F.datum n₂ x₂ β₂).shape := by
  unfold NodeFamily.datum
  rw [rep_of_gen hx₁ hg₁, rep_of_gen hx₂ hg₂]
  exact F.datumAt_shape_eq hx₁ hx₂ hg₁ hg₂ hc

/-! ### Breakpoints are affine in `x`; the order of the forms is constant between breakpoints -/

/-- An affine form `u + v x` (the breakpoints of the class types are of this shape). -/
structure Form where
  u : ℚ
  v : ℚ

def Form.eval (f : Form) (x : ℚ) : ℚ := f.u + f.v * x

lemma phi_eq_eval (T x : ℚ) : phi T x = (⟨T, -(qT T x : ℚ)⟩ : Form).eval x := by
  simp only [phi, Form.eval]; ring

lemma psi_eq_eval (T x : ℚ) : psi T x = (⟨-T, (qT T x : ℚ) + 1⟩ : Form).eval x := by
  simp only [psi, phi, Form.eval]; ring

namespace NodeFamily

/-- All forms that can occur as class-type breakpoints, for any integer `q`: `φ_T = T - q x`,
`ψ_T = (q+1) x - T`, the label bounds `0`, `x`, `x/2` and the first-period offset `c' x`. -/
def formFam (F : NodeFamily) : Set Form :=
  {f | f = ⟨0, 0⟩ ∨ f = ⟨0, 1⟩ ∨ f = ⟨0, 1 / 2⟩ ∨ f = ⟨0, F.cp⟩ ∨
    ∃ T ∈ F.thresholdSet, ∃ q : ℤ, f = ⟨T, -(q : ℚ)⟩ ∨ f = ⟨-T, (q : ℚ) + 1⟩}

/-- The breakpoints in `x`: the positive crossings of two distinct forms.  They are the structural
candidates `D/m` of (R5): a crossing is `x = (u₂ - u₁)/(v₁ - v₂)` with `u₂ - u₁` a sum or difference of
thresholds and `v₁ - v₂ ∈ ℤ`, `ℤ + 1/2` or `ℤ ± c'`. -/
def breaks (F : NodeFamily) : Set ℚ :=
  {x | 0 < x ∧ ∃ f ∈ F.formFam, ∃ g ∈ F.formFam, f ≠ g ∧ f.eval x = g.eval x}

/-- The forms of the cell of `x` (the integers `q_T(x)` frozen). -/
def cellForms (F : NodeFamily) (x : ℚ) : Set Form :=
  {f | f = ⟨0, 0⟩ ∨ f = ⟨0, 1⟩ ∨ f = ⟨0, 1 / 2⟩ ∨ f = ⟨0, F.cp⟩ ∨
    ∃ T ∈ F.thresholdSet, f = ⟨T, -(qT T x : ℚ)⟩ ∨ f = ⟨-T, (qT T x : ℚ) + 1⟩}

lemma cellForms_subset (F : NodeFamily) (x : ℚ) : F.cellForms x ⊆ F.formFam := by
  rintro f (h | h | h | h | ⟨T, hT, h | h⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨T, hT, qT T x, Or.inl h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨T, hT, qT T x, Or.inr h⟩)))

end NodeFamily

/-- A sign change of an affine function on `[x₁, x₂]` gives a root. -/
lemma exists_root_of_nonpos_mul (c d : ℚ) {x₁ x₂ : ℚ} (h12 : x₁ ≤ x₂)
    (hs : (c + d * x₁) * (c + d * x₂) ≤ 0) : ∃ x, x₁ ≤ x ∧ x ≤ x₂ ∧ c + d * x = 0 := by
  by_cases hA : c + d * x₁ = 0
  · exact ⟨x₁, le_rfl, h12, hA⟩
  by_cases hB : c + d * x₂ = 0
  · exact ⟨x₂, h12, le_rfl, hB⟩
  have hlt : (c + d * x₁) * (c + d * x₂) < 0 := lt_of_le_of_ne hs (mul_ne_zero hA hB)
  have hden : (c + d * x₁) - (c + d * x₂) ≠ 0 := by
    intro h
    have h' : c + d * x₁ = c + d * x₂ := by linarith
    rw [h'] at hlt
    nlinarith [mul_self_nonneg (c + d * x₂)]
  have hnn : 0 ≤ (c + d * x₁) / ((c + d * x₁) - (c + d * x₂)) ∧
      0 ≤ (-(c + d * x₂)) / ((c + d * x₁) - (c + d * x₂)) := by
    rcases lt_or_gt_of_ne hA with h | h
    · have hB' : 0 < c + d * x₂ := by nlinarith
      exact ⟨div_nonneg_of_nonpos h.le (by linarith),
        div_nonneg_of_nonpos (by linarith) (by linarith)⟩
    · have hB' : c + d * x₂ < 0 := by nlinarith
      exact ⟨div_nonneg h.le (by linarith), div_nonneg (by linarith) (by linarith)⟩
  have hone : 1 - (c + d * x₁) / ((c + d * x₁) - (c + d * x₂)) =
      (-(c + d * x₂)) / ((c + d * x₁) - (c + d * x₂)) := by
    field_simp
    ring
  refine ⟨x₁ + ((c + d * x₁) / ((c + d * x₁) - (c + d * x₂))) * (x₂ - x₁), ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hnn.1 (sub_nonneg.mpr h12)]
  · have h1t : 0 ≤ 1 - (c + d * x₁) / ((c + d * x₁) - (c + d * x₂)) := by
      rw [hone]; exact hnn.2
    nlinarith [mul_nonneg h1t (sub_nonneg.mpr h12)]
  · field_simp
    ring

/-- A crossing of two forms of the family in an interval is a breakpoint. -/
lemma crossing_mem_breaks (F : NodeFamily) {f g : Form} (hf : f ∈ F.formFam) (hg : g ∈ F.formFam)
    (hne : f ≠ g) {x₁ x₂ : ℚ} (hx₁ : 0 < x₁) (h12 : x₁ ≤ x₂)
    (hs : (f.eval x₁ - g.eval x₁) * (f.eval x₂ - g.eval x₂) ≤ 0) :
    ∃ x, x₁ ≤ x ∧ x ≤ x₂ ∧ x ∈ F.breaks := by
  have hs' : ((f.u - g.u) + (f.v - g.v) * x₁) * ((f.u - g.u) + (f.v - g.v) * x₂) ≤ 0 := by
    have e1 : f.eval x₁ - g.eval x₁ = (f.u - g.u) + (f.v - g.v) * x₁ := by simp only [Form.eval]; ring
    have e2 : f.eval x₂ - g.eval x₂ = (f.u - g.u) + (f.v - g.v) * x₂ := by simp only [Form.eval]; ring
    rwa [e1, e2] at hs
  obtain ⟨x, h1, h2, hx⟩ := exists_root_of_nonpos_mul _ _ h12 hs'
  refine ⟨x, h1, h2, lt_of_lt_of_le hx₁ h1, f, hf, g, hg, hne, ?_⟩
  simp only [Form.eval]; linarith

/-- Order of two forms is preserved on an interval free of breakpoints. -/
lemma NodeFamily.eval_le_preserved (F : NodeFamily) {x₁ x₂ : ℚ} (hx₁ : 0 < x₁) (h12 : x₁ ≤ x₂)
    (hnb : ∀ x, x₁ ≤ x → x ≤ x₂ → x ∉ F.breaks) {f g : Form} (hf : f ∈ F.formFam)
    (hg : g ∈ F.formFam) (h : f.eval x₁ ≤ g.eval x₁) {x : ℚ} (hx1 : x₁ ≤ x) (hx2 : x ≤ x₂) :
    f.eval x ≤ g.eval x := by
  by_contra hlt0
  have hlt := not_le.mp hlt0
  have hne : f ≠ g := by
    rintro rfl; exact lt_irrefl _ hlt
  obtain ⟨x0, h1, h2, hb⟩ := crossing_mem_breaks F hf hg hne hx₁ hx1 (by nlinarith)
  exact hnb x0 h1 (le_trans h2 hx2) hb

lemma NodeFamily.eval_lt_preserved (F : NodeFamily) {x₁ x₂ : ℚ} (hx₁ : 0 < x₁) (h12 : x₁ ≤ x₂)
    (hnb : ∀ x, x₁ ≤ x → x ≤ x₂ → x ∉ F.breaks) {f g : Form} (hf : f ∈ F.formFam)
    (hg : g ∈ F.formFam) (h : f.eval x₁ < g.eval x₁) {x : ℚ} (hx1 : x₁ ≤ x) (hx2 : x ≤ x₂) :
    f.eval x < g.eval x := by
  by_contra hle0
  have hle := not_lt.mp hle0
  have hne : f ≠ g := by
    rintro rfl; exact lt_irrefl _ h
  obtain ⟨x0, h1, h2, hb⟩ := crossing_mem_breaks F hf hg hne hx₁ hx1 (by nlinarith)
  exact hnb x0 h1 (le_trans h2 hx2) hb

/-- `q_T` is constant on an interval free of breakpoints. -/
lemma NodeFamily.qT_eq_of_no_breaks (F : NodeFamily) {x₁ x₂ : ℚ} (hx₁ : 0 < x₁) (h12 : x₁ ≤ x₂)
    (hnb : ∀ x, x₁ ≤ x → x ≤ x₂ → x ∉ F.breaks) {T : ℚ} (hT : T ∈ F.thresholdSet) :
    qT T x₁ = qT T x₂ := by
  have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ h12
  have g0 : (⟨0, 0⟩ : Form) ∈ F.formFam := Or.inl rfl
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · -- q at x₁ < q at x₂: m = q(x₂); T - m x₁ < 0 ≤ T - m x₂
    have hm : (qT T x₂ : ℚ) ≤ T / x₂ := Int.floor_le _
    have hlt : ⌊T / x₁⌋ < qT T x₂ := h
    have h1 := Int.floor_lt.mp hlt
    rw [le_div_iff₀ hx₂] at hm
    rw [div_lt_iff₀ hx₁] at h1
    have hf : (⟨T, -(qT T x₂ : ℚ)⟩ : Form) ∈ F.formFam :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨T, hT, qT T x₂, Or.inl rfl⟩)))
    have hne' : (⟨T, -(qT T x₂ : ℚ)⟩ : Form) ≠ ⟨0, 0⟩ := by
      intro he
      have hu : T = 0 := congrArg Form.u he
      have hv : -(qT T x₂ : ℚ) = 0 := congrArg Form.v he
      have hq0 : (qT T x₂ : ℚ) = 0 := by linarith
      rw [hq0] at h1
      linarith
    obtain ⟨x0, a1, a2, hb⟩ := crossing_mem_breaks F hf g0 hne' hx₁ h12
      (by simp only [Form.eval]; nlinarith)
    exact hnb x0 a1 a2 hb
  · -- q at x₂ < q at x₁: m = q(x₁); T - m x₂ < 0 ≤ T - m x₁
    have hm : (qT T x₁ : ℚ) ≤ T / x₁ := Int.floor_le _
    have hlt : ⌊T / x₂⌋ < qT T x₁ := h
    have h1 := Int.floor_lt.mp hlt
    rw [le_div_iff₀ hx₁] at hm
    rw [div_lt_iff₀ hx₂] at h1
    have hf : (⟨T, -(qT T x₁ : ℚ)⟩ : Form) ∈ F.formFam :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨T, hT, qT T x₁, Or.inl rfl⟩)))
    have hne' : (⟨T, -(qT T x₁ : ℚ)⟩ : Form) ≠ ⟨0, 0⟩ := by
      intro he
      have hu : T = 0 := congrArg Form.u he
      have hv : -(qT T x₁ : ℚ) = 0 := congrArg Form.v he
      have hq0 : (qT T x₁ : ℚ) = 0 := by linarith
      rw [hq0] at h1
      linarith
    obtain ⟨x0, a1, a2, hb⟩ := crossing_mem_breaks F hf g0 hne' hx₁ h12
      (by simp only [Form.eval]; nlinarith)
    exact hnb x0 a1 a2 hb

/-- Between two consecutive forms of a cell, the sign data of `β` is constant along the cell. -/
theorem NodeFamily.sameCell_of_between (F : NodeFamily) {x₁ x₂ β₁ β₂ : ℚ} (hx₁ : 0 < x₁)
    (h12 : x₁ ≤ x₂) (hnb : ∀ x, x₁ ≤ x → x ≤ x₂ → x ∉ F.breaks) {f g : Form}
    (hf : f ∈ F.cellForms x₁) (hg : g ∈ F.cellForms x₁)
    (hcons : ∀ h ∈ F.cellForms x₁, h.eval x₁ ≤ f.eval x₁ ∨ g.eval x₁ ≤ h.eval x₁)
    (hβ₁ : f.eval x₁ < β₁ ∧ β₁ < g.eval x₁) (hβ₂ : f.eval x₂ < β₂ ∧ β₂ < g.eval x₂) :
    SameCell F x₁ β₁ x₂ β₂ := by
  have hfam := F.cellForms_subset x₁
  have bit : ∀ h ∈ F.cellForms x₁, (β₁ ≤ h.eval x₁ ↔ β₂ ≤ h.eval x₂) ∧
      (β₁ < h.eval x₁ ↔ β₂ < h.eval x₂) := by
    intro h hh
    rcases hcons h hh with hA | hB
    · have hA2 := F.eval_le_preserved hx₁ h12 hnb (hfam hh) (hfam hf) hA h12 le_rfl
      refine ⟨⟨fun h' => by linarith, fun h' => by linarith⟩,
        ⟨fun h' => by linarith, fun h' => by linarith⟩⟩
    · have hB2 := F.eval_le_preserved hx₁ h12 hnb (hfam hg) (hfam hh) hB h12 le_rfl
      refine ⟨⟨fun _ => by linarith, fun _ => by linarith⟩,
        ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
  refine ⟨fun T hT => ?_, ?_⟩
  · have hq := F.qT_eq_of_no_breaks hx₁ h12 hnb hT
    have hphi : (⟨T, -(qT T x₁ : ℚ)⟩ : Form) ∈ F.cellForms x₁ :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨T, hT, Or.inl rfl⟩)))
    have hpsi : (⟨-T, (qT T x₁ : ℚ) + 1⟩ : Form) ∈ F.cellForms x₁ :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨T, hT, Or.inr rfl⟩)))
    refine ⟨hq, ?_, ?_⟩
    · have := (bit _ hphi).1
      rw [phi_eq_eval, phi_eq_eval, ← hq]; exact this
    · have := (bit _ hpsi).2
      rw [psi_eq_eval, psi_eq_eval, ← hq]; exact this
  · have hcp : (⟨0, F.cp⟩ : Form) ∈ F.cellForms x₁ := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    have := (bit _ hcp).2
    simpa [Form.eval] using this

/-- The cell of an `x`-interval free of breakpoints: `δ` is constant on it, between consecutive forms
whose order is constant and whose lengths `g - f` are affine in `x`. -/
theorem NodeFamily.datumAt_shape_eq_of_between (F : NodeFamily) {n₁ n₂ : ℕ} {x₁ x₂ β₁ β₂ : ℚ}
    (hx₁ : 0 < x₁) (h12 : x₁ ≤ x₂) (hnb : ∀ x, x₁ ≤ x → x ≤ x₂ → x ∉ F.breaks)
    (hg₁ : Gen F.reflection x₁ β₁) (hg₂ : Gen F.reflection x₂ β₂) {f g : Form}
    (hf : f ∈ F.cellForms x₁) (hg : g ∈ F.cellForms x₁)
    (hcons : ∀ h ∈ F.cellForms x₁, h.eval x₁ ≤ f.eval x₁ ∨ g.eval x₁ ≤ h.eval x₁)
    (hβ₁ : f.eval x₁ < β₁ ∧ β₁ < g.eval x₁) (hβ₂ : f.eval x₂ < β₂ ∧ β₂ < g.eval x₂) :
    (F.datumAt n₁ x₁ β₁).shape = (F.datumAt n₂ x₂ β₂).shape :=
  F.datumAt_shape_eq hx₁ (lt_of_lt_of_le hx₁ h12) hg₁ hg₂
    (F.sameCell_of_between hx₁ h12 hnb hf hg hcons hβ₁ hβ₂)

/-! ### The windows cover the support; the dead flag; the ordered list of node orders -/

lemma NodeFamily.windowEnds_pairwise (F : NodeFamily) :
    F.windowEnds.Pairwise (fun w w' => w.2 ≤ w'.1) := by
  unfold NodeFamily.windowEnds
  rw [List.pairwise_filterMap]
  refine (Finset.sortedLT_sort F.thresholdSet).pairwise.imp_of_mem ?_
  intro a b ha hb hab w hw w' hw'
  have ha' : a ∈ F.thresholdSet := by rwa [Finset.mem_sort] at ha
  have hb' : b ∈ F.thresholdSet := by rwa [Finset.mem_sort] at hb
  obtain ⟨e1, -, -, -, -⟩ := NodeFamily.windowOf_spec ha' (Option.mem_def.mp hw)
  obtain ⟨e2, -, -, -, h5⟩ := NodeFamily.windowOf_spec hb' (Option.mem_def.mp hw')
  by_contra hcon
  have hlt : w'.1 < w.2 := not_le.mp hcon
  exact h5 a ha' ⟨by rw [← e1]; exact hlt, by rw [e2]; exact hab⟩

/-- Every point of the support lies in an elementary window. -/
lemma NodeFamily.exists_window_of_mem_support (F : NodeFamily) {y : ℚ} (hy : y ∈ F.support) :
    ∃ w ∈ F.windowEnds, w.1 < y ∧ y ≤ w.2 := by
  obtain ⟨s, hs, h1, h2⟩ := hy
  have hne : (F.thresholdSet.filter (y ≤ ·)).Nonempty :=
    ⟨s.hi, Finset.mem_filter.mpr ⟨F.hi_mem_thresholdSet hs, h2⟩⟩
  have hbm := Finset.min'_mem _ hne
  rw [Finset.mem_filter] at hbm
  generalize hbdef : (F.thresholdSet.filter (y ≤ ·)).min' hne = b at hbm
  have hne' : (F.thresholdSet.filter (· < b)).Nonempty :=
    ⟨s.lo, Finset.mem_filter.mpr ⟨F.lo_mem_thresholdSet hs, lt_of_lt_of_le h1 hbm.2⟩⟩
  have hw : F.windowOf b = some ((F.thresholdSet.filter (· < b)).max' hne', b) := by
    unfold NodeFamily.windowOf; rw [dif_pos hne']
  refine ⟨_, List.mem_filterMap.mpr ⟨b, ?_, hw⟩, ?_, hbm.2⟩
  · rw [Finset.mem_sort]; exact hbm.1
  · have hm := Finset.max'_mem _ hne'
    rw [Finset.mem_filter] at hm
    by_contra hcon
    have hyle : y ≤ (F.thresholdSet.filter (· < b)).max' hne' := not_lt.mp hcon
    have hbb : b ≤ (F.thresholdSet.filter (· < b)).max' hne' := by
      exact hbdef.symm.le.trans (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hm.1, hyle⟩))
    exact absurd hm.2 (not_lt.mpr hbb)

/-- Within an elementary window, being in the support is a property of the window. -/
lemma NodeFamily.mem_support_iff_of_window (F : NodeFamily) {w : ℚ × ℚ} (hw : w ∈ F.windowEnds)
    {y : ℚ} (h1 : w.1 < y) (h2 : y ≤ w.2) : y ∈ F.support ↔ w.2 ∈ F.support := by
  have hno := (NodeFamily.mem_windowEnds hw).2.2.2
  constructor
  · rintro ⟨s, hs, a, b⟩
    exact ⟨s, hs, (F.covers_iff_of_window h1 h2 hno hs).mp ⟨a, b⟩⟩
  · rintro ⟨s, hs, a, b⟩
    exact ⟨s, hs, (F.covers_iff_of_window h1 h2 hno hs).mpr ⟨a, b⟩⟩

/-- Distinct elementary windows are disjoint. -/
lemma NodeFamily.windowEnds_disjoint (F : NodeFamily) {w w' : ℚ × ℚ} (hw : w ∈ F.windowEnds)
    (hw' : w' ∈ F.windowEnds) (hne : w ≠ w') : Disjoint (Set.Ioc w.1 w.2) (Set.Ioc w'.1 w'.2) := by
  rw [Set.disjoint_left]
  rintro y ⟨a1, a2⟩ ⟨b1, b2⟩
  obtain ⟨hlt, ha, hb, hno⟩ := NodeFamily.mem_windowEnds hw
  obtain ⟨hlt', ha', hb', hno'⟩ := NodeFamily.mem_windowEnds hw'
  have hbeq : w.2 = w'.2 := by
    by_contra hcon
    rcases lt_or_gt_of_ne hcon with h | h
    · exact hno' _ hb ⟨lt_of_lt_of_le b1 a2, h⟩
    · exact hno _ hb' ⟨lt_of_lt_of_le a1 b2, h⟩
  have haeq : w.1 = w'.1 := by
    by_contra hcon
    rcases lt_or_gt_of_ne hcon with h | h
    · exact hno _ ha' ⟨h, by rw [hbeq]; exact hlt'⟩
    · exact hno' _ ha ⟨h, by rw [← hbeq]; exact hlt⟩
  exact hne (Prod.ext haeq hbeq)

/-- **The windows cover the support.**  For any set `C` (in particular a class), the points of `C` in
the support are exactly the points of `C` in the elementary windows whose order data is nonzero-support,
i.e. whose right end lies in the support; the windows are pairwise disjoint (`windowEnds_disjoint`) and
the number of points of the class in a window is the recorded count `Win.cnt`
(`win_cnt_eq`). -/
theorem NodeFamily.inter_support_eq_iUnion (F : NodeFamily) (C : Set ℚ) :
    C ∩ F.support = ⋃ w ∈ {w | w ∈ F.windowEnds ∧ w.2 ∈ F.support}, (C ∩ Set.Ioc w.1 w.2) := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_Ioc, exists_prop]
  constructor
  · rintro ⟨hC, hy⟩
    obtain ⟨w, hw, h1, h2⟩ := F.exists_window_of_mem_support hy
    exact ⟨w, ⟨hw, (F.mem_support_iff_of_window hw h1 h2).mp hy⟩, hC, h1, h2⟩
  · rintro ⟨w, ⟨hw, hws⟩, hC, h1, h2⟩
    exact ⟨hC, (F.mem_support_iff_of_window hw h1 h2).mpr hws⟩

/-- The recorded count of a window is the number of class points in it. -/
theorem NodeFamily.win_cnt_eq (F : NodeFamily) (n : ℕ) (x β a b : ℚ) :
    (F.win n x β a b).cnt = (Cls F.reflection β x ∩ Set.Ioc a b).ncard := rfl

/-! #### The dead flag -/

lemma deadSeg_iff {x : ℚ} (hx : 0 < x) (b A0 : ℚ) (s : Segment) :
    deadSeg x b A0 s ↔ ∀ y ∈ Cls1 b x ∩ Set.Ioc s.lo s.hi, y + A0 < x := by
  unfold deadSeg
  constructor
  · rintro (h | h) y ⟨⟨m, rfl⟩, h1, h2⟩
    · exfalso
      have hm1 : ⌊(s.lo - b) / x⌋ < m := by rw [Int.floor_lt, div_lt_iff₀ hx]; linarith
      have hm2 : m ≤ ⌊(s.hi - b) / x⌋ := by rw [Int.le_floor, le_div_iff₀ hx]; linarith
      omega
    · have hm2 : m ≤ ⌊(s.hi - b) / x⌋ := by rw [Int.le_floor, le_div_iff₀ hx]; linarith
      have hf : ⌊(A0 + b) / x⌋ ≤ -m := by omega
      have h3 : (A0 + b) / x < (⌊(A0 + b) / x⌋ : ℚ) + 1 := Int.lt_floor_add_one _
      have h3' : (⌊(A0 + b) / x⌋ : ℚ) ≤ -(m : ℚ) := by exact_mod_cast hf
      have h4 : (A0 + b) / x < 1 - m := by linarith
      rw [div_lt_iff₀ hx] at h4
      linarith
  · intro h
    by_cases hc : ⌊(s.hi - b) / x⌋ - ⌊(s.lo - b) / x⌋ ≤ 0
    · exact Or.inl hc
    · right
      generalize hk : ⌊(s.hi - b) / x⌋ = k at hc ⊢
      have hy1 : s.lo < b + k * x := by
        have h5 : ⌊(s.lo - b) / x⌋ + 1 ≤ k := by omega
        have h6 : ((⌊(s.lo - b) / x⌋ : ℚ) + 1) ≤ k := by exact_mod_cast h5
        have h7 : (s.lo - b) / x < (⌊(s.lo - b) / x⌋ : ℚ) + 1 := Int.lt_floor_add_one _
        have h8 : (s.lo - b) / x < k := by linarith
        rw [div_lt_iff₀ hx] at h8; linarith
      have hy2 : b + k * x ≤ s.hi := by
        have h9 : (k : ℚ) ≤ (s.hi - b) / x := by rw [← hk]; exact Int.floor_le _
        rw [le_div_iff₀ hx] at h9; linarith
      have h10 := h (b + k * x) ⟨⟨k, rfl⟩, hy1, hy2⟩
      have h7 : ⌊(A0 + b) / x⌋ < 1 - k := by
        rw [Int.floor_lt]; push_cast; rw [div_lt_iff₀ hx]; linarith
      omega

/-- **The closed floor formula is the geometric condition.**  A started sum is dead on a class
exactly when every pole node `y` of the class satisfies `y + A₀ < x` (equivalently `x > A₀ +` the
largest pole node, or there is no pole node): the condition read by row L5. -/
theorem NodeFamily.deadProp_iff_geometric (F : NodeFamily) {x β : ℚ} (hx : 0 < x) :
    F.DeadProp x β ↔
      ∃ A0, F.start = some A0 ∧ ∀ y ∈ Cls F.reflection β x ∩ F.poleSupport, y + A0 < x := by
  unfold NodeFamily.DeadProp
  constructor
  · rintro ⟨A0, hs, h⟩
    refine ⟨A0, hs, ?_⟩
    rintro y ⟨hy, s, hsm, hneg, h1, h2⟩
    rcases hy with hy | ⟨hr, hy⟩
    · exact (deadSeg_iff hx β A0 s).mp (h s hsm hneg).1 y ⟨hy, h1, h2⟩
    · exact (deadSeg_iff hx (-β) A0 s).mp ((h s hsm hneg).2 hr) y ⟨hy, h1, h2⟩
  · rintro ⟨A0, hs, h⟩
    refine ⟨A0, hs, fun s hsm hneg => ⟨?_, fun hr => ?_⟩⟩
    · rw [deadSeg_iff hx]
      rintro y ⟨hy, h1, h2⟩
      exact h y ⟨Or.inl hy, s, hsm, hneg, h1, h2⟩
    · rw [deadSeg_iff hx]
      rintro y ⟨hy, h1, h2⟩
      exact h y ⟨Or.inr ⟨hr, hy⟩, s, hsm, hneg, h1, h2⟩

/-! #### The ordered list of node orders is sorted by position -/

lemma finite_Cls_inter_Ioc {x : ℚ} (hx : 0 < x) (refl : Bool) (β a b : ℚ) :
    (Cls refl β x ∩ Set.Ioc a b).Finite := by
  cases refl
  · rw [Cls_false]; exact finite_Cls1_inter_Ioc hx β a b
  · rw [Cls_true, Set.union_inter_distrib_right]
    exact (finite_Cls1_inter_Ioc hx β a b).union (finite_Cls1_inter_Ioc hx (-β) a b)

lemma sort_append_of_lt (S₁ S₂ : Finset ℚ) (h : ∀ a ∈ S₁, ∀ b ∈ S₂, a < b) :
    (S₁ ∪ S₂).sort (· ≤ ·) = S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·) := by
  apply List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort _)
  · rw [List.sortedLT_iff_pairwise, List.pairwise_append]
    refine ⟨(Finset.sortedLT_sort _).pairwise, (Finset.sortedLT_sort _).pairwise, ?_⟩
    intro a ha b hb
    have ha' : a ∈ S₁ := by rwa [Finset.mem_sort] at ha
    have hb' : b ∈ S₂ := by rwa [Finset.mem_sort] at hb
    exact h a ha' b hb'
  · intro a
    simp [Finset.mem_sort, List.mem_append, Finset.mem_union]

/-- A finite set of points lying in pairwise ordered windows, on each of which `f` is constant, has
its sorted list of `f`-values equal to the concatenation of the constant blocks. -/
lemma sort_map_windows (C : Set ℚ) (f : ℚ → ℤ) :
    ∀ (ws : List (ℚ × ℚ)), ws.Pairwise (fun w w' => w.2 ≤ w'.1) →
    (∀ w ∈ ws, (C ∩ Set.Ioc w.1 w.2).Finite) →
    (∀ w ∈ ws, ∀ y ∈ Set.Ioc w.1 w.2, f y = f w.2) →
    ∀ (S : Finset ℚ), (∀ y, y ∈ S ↔ ∃ w ∈ ws, y ∈ C ∧ w.1 < y ∧ y ≤ w.2) →
    (S.sort (· ≤ ·)).map f =
      ws.flatMap fun w => List.replicate (C ∩ Set.Ioc w.1 w.2).ncard (f w.2) := by
  intro ws
  induction ws with
  | nil =>
    intro _ _ _ S hS
    have : S = ∅ := by
      ext y
      constructor
      · intro hy
        obtain ⟨w, hw, _⟩ := (hS y).mp hy
        simp at hw
      · intro hy
        simp at hy
    subst this
    simp
  | cons w ws ih =>
    intro hpw hfin hf S hS
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    have hS' : ∀ y, y ∈ S ↔ (y ∈ C ∧ w.1 < y ∧ y ≤ w.2) ∨
        ∃ w' ∈ ws, y ∈ C ∧ w'.1 < y ∧ y ≤ w'.2 := by
      intro y
      rw [hS y]
      constructor
      · rintro ⟨w', hw', h⟩
        rcases List.mem_cons.mp hw' with rfl | hw''
        · exact Or.inl h
        · exact Or.inr ⟨w', hw'', h⟩
      · rintro (h | ⟨w', hw', h⟩)
        · exact ⟨w, by simp, h⟩
        · exact ⟨w', List.mem_cons_of_mem _ hw', h⟩
    classical
    obtain ⟨S₁, hS₁⟩ : ∃ S₁ : Finset ℚ, S₁ = S.filter (· ≤ w.2) := ⟨_, rfl⟩
    obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Finset ℚ, S₂ = S.filter (fun y => ¬ y ≤ w.2) := ⟨_, rfl⟩
    have hSeq : S = S₁ ∪ S₂ := by
      ext y
      rw [hS₁, hS₂, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      tauto
    have hm1 : ∀ y, y ∈ S₁ ↔ (y ∈ C ∧ w.1 < y ∧ y ≤ w.2) := by
      intro y
      rw [hS₁, Finset.mem_filter, hS' y]
      constructor
      · rintro ⟨h | ⟨w', hw', hC, h1, h2⟩, hle⟩
        · exact h
        · exfalso
          have := hhead w' hw'
          linarith
      · rintro ⟨hC, h1, h2⟩
        exact ⟨Or.inl ⟨hC, h1, h2⟩, h2⟩
    have hm2 : ∀ y, y ∈ S₂ ↔ ∃ w' ∈ ws, y ∈ C ∧ w'.1 < y ∧ y ≤ w'.2 := by
      intro y
      rw [hS₂, Finset.mem_filter, hS' y]
      constructor
      · rintro ⟨h | h, hle⟩
        · exact absurd h.2.2 hle
        · exact h
      · rintro ⟨w', hw', hC, h1, h2⟩
        refine ⟨Or.inr ⟨w', hw', hC, h1, h2⟩, ?_⟩
        have := hhead w' hw'
        intro hle
        linarith
    have hlt : ∀ a ∈ S₁, ∀ b ∈ S₂, a < b := by
      intro a ha b hb
      have h1 := ((hm1 a).mp ha).2.2
      have h2 : ¬ b ≤ w.2 := by
        rw [hS₂, Finset.mem_filter] at hb
        exact hb.2
      exact lt_of_le_of_lt h1 (not_le.mp h2)
    have hcard : S₁.card = (C ∩ Set.Ioc w.1 w.2).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext y
      simp only [Finset.mem_coe, Set.mem_inter_iff, Set.mem_Ioc]
      exact hm1 y
    have hblock : (S₁.sort (· ≤ ·)).map f = List.replicate (C ∩ Set.Ioc w.1 w.2).ncard (f w.2) := by
      have hconst : (S₁.sort (· ≤ ·)).map f = (S₁.sort (· ≤ ·)).map (fun _ => f w.2) := by
        apply List.map_congr_left
        intro y hy
        have hy' : y ∈ S₁ := by rwa [Finset.mem_sort] at hy
        obtain ⟨_, h1, h2⟩ := (hm1 y).mp hy'
        exact hf w (by simp) y ⟨h1, h2⟩
      rw [hconst, List.map_const', Finset.length_sort, hcard]
    rw [hSeq, sort_append_of_lt S₁ S₂ hlt, List.map_append, hblock, List.flatMap_cons]
    congr 1
    exact ih htail (fun w' hw' => hfin w' (List.mem_cons_of_mem _ hw'))
      (fun w' hw' => hf w' (List.mem_cons_of_mem _ hw')) S₂ hm2

/-- The points of the class lying in the elementary windows (the nodes the datum accounts for). -/
noncomputable def NodeFamily.classNodes (F : NodeFamily) {x : ℚ} (hx : 0 < x) (b : ℚ) : Finset ℚ :=
  F.windowEnds.toFinset.biUnion fun w => (finite_Cls_inter_Ioc hx F.reflection b w.1 w.2).toFinset

lemma NodeFamily.mem_classNodes (F : NodeFamily) {x : ℚ} (hx : 0 < x) (b y : ℚ) :
    y ∈ F.classNodes hx b ↔ ∃ w ∈ F.windowEnds, y ∈ Cls F.reflection b x ∧ w.1 < y ∧ y ≤ w.2 := by
  unfold NodeFamily.classNodes
  simp only [Finset.mem_biUnion, List.mem_toFinset, Set.Finite.mem_toFinset, Set.mem_inter_iff,
    Set.mem_Ioc]

/-- **The ordered list of node orders is the list of node orders sorted by position** (the list read
by L4 and, through its last pole entry, by L3): the nodes of the class lying in the windows, sorted by
position, with the profile of each. -/
theorem NodeFamily.orderList_datumAt (F : NodeFamily) {x : ℚ} (hx : 0 < x) (n : ℕ) (b : ℚ) :
    (F.datumAt n x b).orderList = ((F.classNodes hx b).sort (· ≤ ·)).map F.profile := by
  have key := sort_map_windows (Cls F.reflection b x) F.profile F.windowEnds F.windowEnds_pairwise
    (fun w _ => finite_Cls_inter_Ioc hx F.reflection b w.1 w.2)
    (fun w hw y hy => by
      have := NodeFamily.profile_eq_of_mem_windowEnds hw hy.1 hy.2
      exact this)
    (F.classNodes hx b) (F.mem_classNodes hx b)
  rw [key]
  clear key
  unfold NodeDatum.orderList NodeFamily.datumAt
  show (F.windowEnds.map fun w => F.win n x b w.1 w.2).flatMap
      (fun v => List.replicate v.cnt (v.zero - v.pole)) = _
  induction F.windowEnds with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.flatMap_cons, ih]; rfl

/-! ### The other local data: multicoset classes and the point ∞ -/

/-- The `(kind, order)` of the coset reached at step `k`: coset `(c₀ + k g) mod q`. -/
def cosetAt (prof : List CosetOrder) (q : ℕ) (c0 g : ℤ) (k : ℕ) : Option CosetOrder :=
  prof[((c0 + (k : ℤ) * g) % (q : ℤ)).toNat]?

/-- Local datum of a multicoset class (L8): the number of pole points and the net order of the class
`c₀, c₀ + g, …, c₀ + (N-1) g` (cosets mod `q`). -/
structure MultiDatum where
  r : ℕ
  e : ℤ

def multiDatum (prof : List CosetOrder) (q N : ℕ) (c0 g : ℤ) : MultiDatum :=
  { r := ((List.range N).filter fun k =>
      match cosetAt prof q c0 g k with
      | some ⟨.pole, _⟩ => true
      | _ => false).length
    e := ((List.range N).map fun k =>
      match cosetAt prof q c0 g k with
      | some ⟨.pole, o⟩ => -(o : ℤ)
      | some ⟨.zero, o⟩ => (o : ℤ)
      | _ => 0).sum }

/-- The multicoset datum depends only on the residues of `c₀` and `g` modulo `q`. -/
theorem multiDatum_congr (prof : List CosetOrder) (q N : ℕ) {c0 c0' g g' : ℤ}
    (h0 : Int.ModEq (q : ℤ) c0 c0') (hg : Int.ModEq (q : ℤ) g g') :
    multiDatum prof q N c0 g = multiDatum prof q N c0' g' := by
  have key : ∀ k : ℕ, cosetAt prof q c0 g k = cosetAt prof q c0' g' k := by
    intro k
    unfold cosetAt
    have : (c0 + (k : ℤ) * g) % (q : ℤ) = (c0' + (k : ℤ) * g') % (q : ℤ) :=
      h0.add (hg.mul_left (k : ℤ))
    rw [this]
  unfold multiDatum
  simp only [key]

/-- The datum of the point `∞` of a point form (L9). -/
inductive InfDatum
  | polar (slots : ℚ) (rung : ℤ)
  | disc (rank offset : ℤ)

/-- At `x`, a polar `∞` has `(a + b x)₊` slots at its rung; a disc `∞` carries its block. -/
def InfPoint.datum : InfPoint → ℚ → InfDatum
  | .polar a b rung, x => .polar (max 0 (a + b * x)) rung
  | .disc r o, _ => .disc r o

/-- A local datum of a class of any point kind read by the rows L1-L9 and R-jet. -/
inductive LocalDatum
  | node (d : NodeDatum)
  | multi (d : MultiDatum)
  | inf (d : InfDatum)

end CatalanCore.Uniform.Content.Generic.UR
