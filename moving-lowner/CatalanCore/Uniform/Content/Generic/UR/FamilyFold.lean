module

public import CatalanCore.Uniform.Content.Generic.UR.FamilyRankRefl

@[expose] public section

/-!
# The fold of a reflected family: the core reflected statements for every family (no `hpos`)

A reflected `NodeFamily` may carry segments below `0` (HOL's split schemes set `reflection` with
arbitrary segments).  The configuration `Conf.ofFamilyRefl` reads the order profile only at the positive
positions `|a|/n`, so only the part of every segment above `0` matters.  The **fold**
`F.fold` is the family with every segment cut to `(max lo 0, hi]` (dropped when empty); everything else
(jet order `J`, start, twist, character, centre, reflection, ...) is unchanged.  It satisfies the core's
`hpos : 0 ≤ lo` (and `lo < hi`), and

* `reflMat_fold`, `reflMatRam_fold`: the class matrices of `F` and `F.fold` are equal (the two
  configurations differ only by points of order `0`, which carry no form);
* `bulk_fold`: `Bulk` of `F` gives `Bulk` of `F.fold`;
* the sums over classes of the orders agree (`netC_fold`, `sum_cls_poleOrd_fold`, ...).

The datum `δ(C)` is read on the fold (`F.fold.datum`): the core reflected statements hold for every
reflected `F` with the datum, `n₀` and `ramDim` of `F.fold` (the `*_fold` corollaries below).
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

noncomputable section

/-! ### The fold -/

/-- The fold of a family: segments cut at `0` (and dropped when empty above `0`). -/
def NodeFamily.fold (F : NodeFamily) : NodeFamily :=
  { F with segments := F.segments.filterMap fun s =>
      if max s.lo 0 < s.hi then some { s with lo := max s.lo 0 } else none }

namespace NodeFamily

variable (F : NodeFamily)

@[simp] lemma fold_reflection : F.fold.reflection = F.reflection := rfl
@[simp] lemma fold_J : F.fold.J = F.J := rfl
@[simp] lemma fold_start : F.fold.start = F.start := rfl
@[simp] lemma fold_twist : F.fold.twist = F.twist := rfl
@[simp] lemma fold_character : F.fold.character = F.character := rfl
@[simp] lemma fold_centerOrder : F.fold.centerOrder = F.centerOrder := rfl
@[simp] lemma fold_truncateAtDim : F.fold.truncateAtDim = F.truncateAtDim := rfl
@[simp] lemma fold_k0 (n : ℕ) : F.fold.k0 n = F.k0 n := rfl
lemma fold_coefZ (n : ℕ) (K : Type*) [Field K] : F.fold.coefZ n K = F.coefZ n K := rfl

lemma fold_lo_lt_hi : ∀ s ∈ F.fold.segments, s.lo < s.hi := by
  intro s hs
  unfold NodeFamily.fold at hs
  obtain ⟨s0, _, h⟩ := List.mem_filterMap.mp hs
  split_ifs at h with hm
  · cases h; exact hm

/-- The folded family has all segments above `0`. -/
lemma fold_hpos : ∀ s ∈ F.fold.segments, 0 ≤ s.lo := by
  intro s hs
  unfold NodeFamily.fold at hs
  obtain ⟨s0, _, h⟩ := List.mem_filterMap.mp hs
  split_ifs at h with hm
  · cases h; exact le_max_right _ _

lemma fold_hhi : ∀ s ∈ F.fold.segments, 0 ≤ s.hi := fun s hs =>
  le_trans (F.fold_hpos s hs) (F.fold_lo_lt_hi s hs).le

lemma profile_eq_sum (y : ℚ) :
    F.profile y = (F.segments.map fun s => if s.lo < y ∧ y ≤ s.hi then s.order else 0).sum := by
  unfold NodeFamily.profile NodeFamily.zprof NodeFamily.pprof
  generalize F.segments = l
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    by_cases hc : s.lo < y ∧ y ≤ s.hi
    · rcases lt_trichotomy s.order 0 with h | h | h
      · have h' : ¬ 0 < s.order := not_lt.mpr h.le
        simp [hc, h, h']
        omega
      · simp [hc, h]
      · have h' : ¬ s.order < 0 := not_lt.mpr h.le
        simp [hc, h, h']
        try omega
    · simp [hc]

lemma fold_sum (y : ℚ) (hy : 0 < y) (l : List Segment) :
    ((l.filterMap fun s => if max s.lo 0 < s.hi then some { s with lo := max s.lo 0 } else none).map
        fun s => if s.lo < y ∧ y ≤ s.hi then s.order else 0).sum =
      (l.map fun s => if s.lo < y ∧ y ≤ s.hi then s.order else 0).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    by_cases hm : max s.lo 0 < s.hi
    · simp only [List.filterMap_cons, if_pos hm, List.map_cons, List.sum_cons, ih]
      have : (max s.lo 0 < y ∧ y ≤ s.hi) ↔ (s.lo < y ∧ y ≤ s.hi) := by
        rw [max_lt_iff]; constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, hy⟩, h3⟩
      simp only [this]
    · simp only [List.filterMap_cons, if_neg hm, List.map_cons, List.sum_cons, ih]
      have : ¬ (s.lo < y ∧ y ≤ s.hi) := by
        rintro ⟨h1, h2⟩
        apply hm
        rcases le_or_gt 0 s.lo with h | h
        · rw [max_eq_left h]; linarith
        · rw [max_eq_right h.le]; linarith
      simp [this]

/-- Away from `0` the folded family has the same order profile. -/
lemma fold_profile {y : ℚ} (hy : 0 < y) : F.fold.profile y = F.profile y := by
  rw [profile_eq_sum, profile_eq_sum]
  exact fold_sum y hy F.segments

lemma fold_support_sub {y : ℚ} (hy : y ∈ F.fold.support) : y ∈ F.support := by
  obtain ⟨s, hs, h1, h2⟩ := hy
  unfold NodeFamily.fold at hs
  obtain ⟨s0, hs0, h⟩ := List.mem_filterMap.mp hs
  split_ifs at h with hm
  · cases h
    exact ⟨s0, hs0, lt_of_le_of_lt (le_max_left _ _) h1, h2⟩

end NodeFamily

/-! ### The configurations of `F` and `F.fold` -/

lemma Conf.ofFamilyRefl_fold_ord (F : NodeFamily) {n : ℕ} (hn : 0 < n) (a : ℤ) :
    (Conf.ofFamilyRefl F.fold n).ord a = (Conf.ofFamilyRefl F n).ord a := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  by_cases ha : a = 0
  · subst ha; rfl
  · rw [Conf.ord_ofFamilyRefl_of_ne _ n ha, Conf.ord_ofFamilyRefl_of_ne _ n ha]
    exact F.fold_profile (div_pos (by exact_mod_cast abs_pos.mpr ha) hn')

lemma Conf.ofFamilyRefl_fold_win (F : NodeFamily) (n : ℕ) (a : ℤ) :
    (Conf.ofFamilyRefl F.fold n).win a = (Conf.ofFamilyRefl F n).win a := rfl

/-- A point of `F.fold` is a point of `F`. -/
lemma Conf.ofFamilyRefl_fold_pts_sub (F : NodeFamily) {n : ℕ} (hn : 0 < n) {a : ℤ}
    (ha : a ∈ (Conf.ofFamilyRefl F.fold n).pts) : a ∈ (Conf.ofFamilyRefl F n).pts := by
  rw [Conf.mem_pts_ofFamilyRefl] at ha ⊢
  rw [Conf.mem_pts_ofFamilyPos _ hn, Conf.mem_pts_ofFamilyPos _ hn] at ha
  rw [Conf.mem_pts_ofFamilyPos _ hn, Conf.mem_pts_ofFamilyPos _ hn]
  rcases ha with h | h | h
  · exact Or.inl (F.fold_support_sub h)
  · exact Or.inr (Or.inl (F.fold_support_sub h))
  · exact Or.inr (Or.inr h)

/-- A point of `F` of nonzero order is a point of `F.fold`. -/
lemma Conf.ofFamilyRefl_fold_pts_of_ord (F : NodeFamily) {n : ℕ} (hn : 0 < n) {a : ℤ}
    (ha : a ∈ (Conf.ofFamilyRefl F n).pts) (ho : (Conf.ofFamilyRefl F n).ord a ≠ 0) :
    a ∈ (Conf.ofFamilyRefl F.fold n).pts := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  by_cases h0 : a = 0
  · subst h0
    rw [Conf.mem_pts_ofFamilyRefl]
    right; right
    refine ⟨rfl, ?_⟩
    have : (Conf.ofFamilyRefl F n).ord 0 ≠ 0 := ho
    simp only [Conf.ofFamilyRefl, if_true] at this
    cases hc : F.centerOrder with
    | none => simp [hc] at this
    | some c => simp [hc]
  · have hy : (0 : ℚ) < ((|a| : ℤ) : ℚ) / n := div_pos (by exact_mod_cast abs_pos.mpr h0) hn'
    have hsup : (((|a| : ℤ) : ℚ) / n) ∈ F.fold.support := by
      by_contra hns
      apply ho
      rw [Conf.ord_ofFamilyRefl_of_ne _ n h0, ← F.fold_profile hy]
      exact profile_eq_zero_of_notMem _ hns
    rw [Conf.mem_pts_ofFamilyRefl, Conf.mem_pts_ofFamilyPos _ hn, Conf.mem_pts_ofFamilyPos _ hn]
    rcases abs_choice a with e | e
    · left; rw [e] at hsup; exact hsup
    · right; left; rw [e] at hsup; push_cast at hsup; exact hsup

lemma Conf.ofFamilyRefl_fold_pts_iff (F : NodeFamily) {n : ℕ} (hn : 0 < n) {a : ℤ}
    (ho : (Conf.ofFamilyRefl F n).ord a ≠ 0) :
    a ∈ (Conf.ofFamilyRefl F.fold n).pts ↔ a ∈ (Conf.ofFamilyRefl F n).pts :=
  ⟨Conf.ofFamilyRefl_fold_pts_sub F hn, fun h => Conf.ofFamilyRefl_fold_pts_of_ord F hn h ho⟩

/-! ### Equal forms from equal orders -/

section Congr

variable {K : Type*} [Field K]

lemma Conf.Ureg_congr (c c' : Conf) (hord : ∀ a, c.ord a = c'.ord a)
    (hpts : ∀ a, c.ord a ≠ 0 → (a ∈ c.pts ↔ a ∈ c'.pts)) (a : ℤ) :
    (c.Ureg a : PowerSeries K) = c'.Ureg a := by
  classical
  unfold Conf.Ureg
  have key : ∀ d : Conf, (∀ b, d.ord b = c.ord b) →
      ∏ b ∈ d.pts.erase a, facPow (((a - b : ℤ)) : K) (d.ord b) =
      ∏ b ∈ (d.pts.erase a).filter (fun b => d.ord b ≠ 0), facPow (((a - b : ℤ)) : K) (d.ord b) := by
    intro d _
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) ?_
    intro b hb hnb
    have : d.ord b = 0 := by
      by_contra h
      exact hnb (Finset.mem_filter.mpr ⟨hb, h⟩)
    simp [this, facPow]
  rw [key c (fun _ => rfl), key c' (fun b => (hord b).symm)]
  congr 1
  · ext b
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, (hpts b h3).mp h2⟩, by rw [← hord b]; exact h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h3' : c.ord b ≠ 0 := by rw [hord b]; exact h3
      exact ⟨⟨h1, (hpts b h3').mpr h2⟩, h3'⟩
  · funext b
    rw [hord b]

lemma Conf.readJet_congr (c c' : Conf) (hord : ∀ a, c.ord a = c'.ord a)
    (hwin : ∀ a, c.win a = c'.win a) (hpts : ∀ a, c.ord a ≠ 0 → (a ∈ c.pts ↔ a ∈ c'.pts))
    (J : ℕ) (Ω : ℤ → ℕ → K) (cf : ℤ → K) (a : ℤ) :
    c.readJet J Ω cf a = c'.readJet J Ω cf a := by
  unfold Conf.readJet Conf.poleOrd
  rw [hord a, hwin a, Conf.Ureg_congr c c' hord hpts a]

lemma Conf.readJet_of_ord_zero (c : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (cf : ℤ → K) {a : ℤ}
    (h : c.ord a = 0) : c.readJet J Ω cf a = 0 := by
  simp [Conf.readJet, Conf.poleOrd, h, readJetU]

lemma classFormG_congr (c c' : Conf) (hord : ∀ a, c.ord a = c'.ord a)
    (hwin : ∀ a, c.win a = c'.win a) (hpts : ∀ a, c.ord a ≠ 0 → (a ∈ c.pts ↔ a ∈ c'.pts))
    (J : ℕ) (Ω : ℤ → ℕ → K) (cf : ℤ → K) (p : ℕ) (ρ : ℤ) :
    classFormG c J Ω cf p ρ = classFormG c' J Ω cf p ρ := by
  classical
  refine LinearMap.ext fun Γ => ?_
  unfold classFormG
  rw [formG_apply, formG_apply]
  have e1 : ∑ a ∈ c.cls p ρ, c.readJet J Ω cf a (Γ a) =
      ∑ a ∈ (c.cls p ρ).filter (fun a => c.ord a ≠ 0), c.readJet J Ω cf a (Γ a) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro a ha hna
    have : c.ord a = 0 := by
      by_contra h
      exact hna (Finset.mem_filter.mpr ⟨ha, h⟩)
    simp [Conf.readJet_of_ord_zero c J Ω cf this]
  have e2 : ∑ a ∈ c'.cls p ρ, c'.readJet J Ω cf a (Γ a) =
      ∑ a ∈ (c'.cls p ρ).filter (fun a => c'.ord a ≠ 0), c'.readJet J Ω cf a (Γ a) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro a ha hna
    have : c'.ord a = 0 := by
      by_contra h
      exact hna (Finset.mem_filter.mpr ⟨ha, h⟩)
    simp [Conf.readJet_of_ord_zero c' J Ω cf this]
  rw [e1, e2]
  have hset : (c.cls p ρ).filter (fun a => c.ord a ≠ 0) = (c'.cls p ρ).filter (fun a => c'.ord a ≠ 0) := by
    ext a
    simp only [Finset.mem_filter, Conf.mem_cls]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨(hpts a h3).mp h1, h2⟩, by rw [← hord a]; exact h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h3' : c.ord a ≠ 0 := by rw [hord a]; exact h3
      exact ⟨⟨(hpts a h3').mpr h1, h2⟩, h3'⟩
  rw [hset]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := (Finset.mem_filter.mp ha).2
  rw [Conf.readJet_congr c c' hord hwin hpts J Ω cf a]

/-- Sums over a class of a function vanishing at order `0` agree. -/
lemma Conf.sum_cls_congr {M : Type*} [AddCommMonoid M] (c c' : Conf)
    (hord : ∀ a, c.ord a = c'.ord a) (hpts : ∀ a, c.ord a ≠ 0 → (a ∈ c.pts ↔ a ∈ c'.pts))
    (g : ℤ → M) (hg : ∀ a, c.ord a = 0 → g a = 0) (p : ℕ) (ρ : ℤ) (q : ℤ → Prop)
    [DecidablePred q] :
    ∑ a ∈ (c.cls p ρ).filter q, g a = ∑ a ∈ (c'.cls p ρ).filter q, g a := by
  classical
  have e : ∀ d : Conf, (∀ a, d.ord a = c.ord a) →
      ∑ a ∈ (d.cls p ρ).filter q, g a =
        ∑ a ∈ ((d.cls p ρ).filter q).filter (fun a => c.ord a ≠ 0), g a := by
    intro d hd
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro a ha hna
    have : c.ord a = 0 := by
      by_contra h
      exact hna (Finset.mem_filter.mpr ⟨ha, h⟩)
    exact hg a this
  rw [e c (fun _ => rfl), e c' (fun a => (hord a).symm)]
  congr 1
  ext a
  simp only [Finset.mem_filter, Conf.mem_cls]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩
    exact ⟨⟨⟨(hpts a h3).mp h1, h2⟩, h4⟩, h3⟩
  · rintro ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩
    exact ⟨⟨⟨(hpts a h3).mpr h1, h2⟩, h4⟩, h3⟩

lemma Conf.Bulk_mono {v : AddValuation K (WithTop ℤ)} {p : ℕ} {ρ : ℤ} (c c' : Conf)
    (hsub : ∀ a, a ∈ c'.pts → a ∈ c.pts) (hwin : ∀ a, c'.win a = c.win a)
    (hB : Bulk v c p ρ) : Bulk v c' p ρ := by
  have hcls : ∀ a, a ∈ c'.cls p ρ → a ∈ c.cls p ρ := fun a ha =>
    Conf.mem_cls.mpr ⟨hsub a (Conf.mem_cls.mp ha).1, (Conf.mem_cls.mp ha).2⟩
  refine ⟨hB.int, hB.dvd, ?_, ?_, ?_⟩
  · intro a ha b hb hne
    exact hB.same a (hcls a ha) b (hcls b hb) hne
  · intro a ha b hb hnb
    refine hB.other a (hcls a ha) b (hsub b hb) fun hc => hnb ?_
    exact Conf.mem_cls.mpr ⟨hb, (Conf.mem_cls.mp hc).2⟩
  · intro a ha i hi1 hi2
    refine hB.win_ub a (hcls a ha) i hi1 ?_
    rw [← hwin a]; exact hi2

end Congr

/-! ### Class matrices and the glue are those of the fold -/

section Glue

variable {K : Type*} [Field K]

lemma fold_hpts (F : NodeFamily) {n : ℕ} (hn : 0 < n) (a : ℤ)
    (ho : (Conf.ofFamilyRefl F n).ord a ≠ 0) :
    a ∈ (Conf.ofFamilyRefl F n).pts ↔ a ∈ (Conf.ofFamilyRefl F.fold n).pts :=
  (Conf.ofFamilyRefl_fold_pts_iff F hn ho).symm

/-- **The class matrix of a reflected family is that of its fold.** -/
theorem NodeFamily.reflMat_fold (F : NodeFamily) {n : ℕ} (hn : 0 < n) (p : ℕ) (r : ℤ)
    (Ω : ℤ → ℕ → K) (h : ℕ) : F.fold.reflMat n p r Ω h = F.reflMat n p r Ω h := by
  show gramG (classFormG (Conf.ofFamilyRefl F.fold n) F.J Ω (F.coefZ n K) p r +
      classFormG (Conf.ofFamilyRefl F.fold n) F.J Ω (F.coefZ n K) p (-r)) (qFam (Polynomial.X ^ 2) h) =
    gramG (classFormG (Conf.ofFamilyRefl F n) F.J Ω (F.coefZ n K) p r +
      classFormG (Conf.ofFamilyRefl F n) F.J Ω (F.coefZ n K) p (-r)) (qFam (Polynomial.X ^ 2) h)
  have hc : ∀ ρ, classFormG (Conf.ofFamilyRefl F.fold n) F.J Ω (F.coefZ n K) p ρ =
      classFormG (Conf.ofFamilyRefl F n) F.J Ω (F.coefZ n K) p ρ := fun ρ =>
    (classFormG_congr (Conf.ofFamilyRefl F n) (Conf.ofFamilyRefl F.fold n)
      (fun a => (Conf.ofFamilyRefl_fold_ord F hn a).symm) (fun a => rfl)
      (fun a ho => fold_hpts F hn a ho) F.J Ω (F.coefZ n K) p ρ).symm
  rw [hc r, hc (-r)]

theorem NodeFamily.reflMatRam_fold (F : NodeFamily) {n : ℕ} (hn : 0 < n) (p : ℕ)
    (Ω : ℤ → ℕ → K) (h : ℕ) : F.fold.reflMatRam n p Ω h = F.reflMatRam n p Ω h := by
  show gramG (classFormG (Conf.ofFamilyRefl F.fold n) F.J Ω (F.coefZ n K) p 0)
      (qFam (Polynomial.X ^ 2) h) =
    gramG (classFormG (Conf.ofFamilyRefl F n) F.J Ω (F.coefZ n K) p 0) (qFam (Polynomial.X ^ 2) h)
  rw [(classFormG_congr (Conf.ofFamilyRefl F n) (Conf.ofFamilyRefl F.fold n)
      (fun a => (Conf.ofFamilyRefl_fold_ord F hn a).symm) (fun a => rfl)
      (fun a ho => fold_hpts F hn a ho) F.J Ω (F.coefZ n K) p 0).symm]

/-- `Bulk` of the configuration of `F` gives `Bulk` of that of its fold. -/
theorem bulk_fold {v : AddValuation K (WithTop ℤ)} (F : NodeFamily) {n : ℕ} (hn : 0 < n) {p : ℕ}
    {ρ : ℤ} (hB : Bulk v (Conf.ofFamilyRefl F n) p ρ) : Bulk v (Conf.ofFamilyRefl F.fold n) p ρ :=
  Conf.Bulk_mono _ _ (fun a ha => Conf.ofFamilyRefl_fold_pts_sub F hn ha) (fun a => rfl) hB

theorem netC_fold (F : NodeFamily) {n : ℕ} (hn : 0 < n) (p : ℕ) (ρ : ℤ) :
    (Conf.ofFamilyRefl F.fold n).netC p ρ = (Conf.ofFamilyRefl F n).netC p ρ := by
  unfold Conf.netC
  have := Conf.sum_cls_congr (M := ℤ) (Conf.ofFamilyRefl F n) (Conf.ofFamilyRefl F.fold n)
    (fun a => (Conf.ofFamilyRefl_fold_ord F hn a).symm) (fun a ho => fold_hpts F hn a ho)
    (fun a => (Conf.ofFamilyRefl F n).ord a) (fun a h => h) p ρ (fun _ => True)
  rw [Finset.filter_true_of_mem (fun _ _ => trivial),
    Finset.filter_true_of_mem (fun _ _ => trivial)] at this
  calc ∑ a ∈ (Conf.ofFamilyRefl F.fold n).cls p ρ, (Conf.ofFamilyRefl F.fold n).ord a
      = ∑ a ∈ (Conf.ofFamilyRefl F.fold n).cls p ρ, (Conf.ofFamilyRefl F n).ord a :=
        Finset.sum_congr rfl fun a _ => Conf.ofFamilyRefl_fold_ord F hn a
    _ = _ := this.symm

theorem sum_cls_poleOrd_fold (F : NodeFamily) {n : ℕ} (hn : 0 < n) (p : ℕ) (ρ : ℤ)
    (q : ℤ → Prop) [DecidablePred q] :
    ∑ a ∈ ((Conf.ofFamilyRefl F.fold n).cls p ρ).filter q, (Conf.ofFamilyRefl F.fold n).poleOrd a =
      ∑ a ∈ ((Conf.ofFamilyRefl F n).cls p ρ).filter q, (Conf.ofFamilyRefl F n).poleOrd a := by
  have := Conf.sum_cls_congr (M := ℕ) (Conf.ofFamilyRefl F n) (Conf.ofFamilyRefl F.fold n)
    (fun a => (Conf.ofFamilyRefl_fold_ord F hn a).symm) (fun a ho => fold_hpts F hn a ho)
    (fun a => (Conf.ofFamilyRefl F n).poleOrd a)
    (fun a h => by simp [Conf.poleOrd, h]) p ρ q
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) this.symm
  simp [Conf.poleOrd, Conf.ofFamilyRefl_fold_ord F hn a]

lemma sum_cls_poleOrd_fold' (F : NodeFamily) {n : ℕ} (hn : 0 < n) (p : ℕ) (ρ : ℤ) :
    ∑ a ∈ (Conf.ofFamilyRefl F.fold n).cls p ρ, (Conf.ofFamilyRefl F.fold n).poleOrd a =
      ∑ a ∈ (Conf.ofFamilyRefl F n).cls p ρ, (Conf.ofFamilyRefl F n).poleOrd a := by
  simpa using sum_cls_poleOrd_fold F hn p ρ (fun _ => True)

end Glue

/-! ### The core reflected statements for every reflected family (datum read on the fold) -/

section Corollaries

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

theorem netC_ofFamilyRefl_fold (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (r : ℤ) (hr : ¬ (p : ℤ) ∣ 2 * r) :
    (Conf.ofFamilyRefl F n).netC p r = (F.fold.datum n ((p : ℚ) / n) ((r : ℚ) / n)).netOrder := by
  rw [← netC_fold F hn p r]
  exact netC_ofFamilyRefl F.fold hF F.fold_hpos hn hp r hr

theorem netC_ofFamilyRefl_ram_fold (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) : (Conf.ofFamilyRefl F n).netC p 0 = F.fold.n0 n p := by
  rw [← netC_fold F hn p 0]
  exact netC_ofFamilyRefl_ram F.fold hF F.fold_hpos hn hp

theorem rank_le_dim_refl_fold (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (r : ℤ) (hr : ¬ (p : ℤ) ∣ 2 * r) :
    ∑ a ∈ (Conf.ofFamilyRefl F n).cls p r, (Conf.ofFamilyRefl F n).poleOrd a ≤
      (F.fold.datum n ((p : ℚ) / n) ((r : ℚ) / n)).dim := by
  rw [← sum_cls_poleOrd_fold' F hn p r]
  exact rank_le_dim_refl F.fold hF F.fold_hpos hn hp r hr

theorem rank_ram_pos_le_dim_fold (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) :
    ∑ a ∈ ((Conf.ofFamilyRefl F n).cls p 0).filter (fun a => 0 < a),
        (Conf.ofFamilyRefl F n).poleOrd a ≤ (F.fold.datum n ((p : ℚ) / n) 0).dim := by
  rw [← sum_cls_poleOrd_fold F hn p 0 (fun a => 0 < a)]
  exact rank_ram_pos_le_dim F.fold hF F.fold_hpos hn hp

theorem reflMat_minor_eq_zero_fold (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) (r : ℤ) (hr : ¬ (p : ℤ) ∣ 2 * r) (Ω : ℤ → ℕ → K) {h j : ℕ}
    (hj : (F.fold.datum n ((p : ℚ) / n) ((r : ℚ) / n)).dim < j) (f g : Fin j → Fin h) :
    ((F.reflMat n p r Ω h).submatrix f g).det = 0 := by
  rw [← NodeFamily.reflMat_fold F hn]
  exact reflMat_minor_eq_zero F.fold hF F.fold_hpos hn hp r hr Ω hj f g

theorem reflMatRam_minor_eq_zero_fold (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) (Ω : ℤ → ℕ → K) {h j : ℕ} (hj : F.fold.ramDim n p < j)
    (f g : Fin j → Fin h) : ((F.reflMatRam n p Ω h).submatrix f g).det = 0 := by
  rw [← NodeFamily.reflMatRam_fold F hn]
  exact reflMatRam_minor_eq_zero F.fold hF F.fold_hpos hn hp Ω hj f g

/-- **Row L1, generic reflected y-class, for every reflected family** (`ur_L1_refl` without `hpos`; the
datum is that of the fold). -/
theorem ur_L1_refl_fold (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (r : ℤ) (hr : ¬ (p : ℤ) ∣ 2 * r) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hB : Bulk v (Conf.ofFamilyRefl F n) p r) (hB' : Bulk v (Conf.ofFamilyRefl F n) p (-r))
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (lin ((F.fold.datum n ((p : ℚ) / n) ((r : ℚ) / n)).netOrder - F.J) h)
      (F.reflMat n p r Ω h) := by
  have := ur_L1_refl_of_trunc F.fold hF F.fold_hpos hn hp r hr Ω h (bulk_fold F hn hB)
    (bulk_fold F hn hB') hΩ hc
  rwa [NodeFamily.reflMat_fold F hn] at this

theorem ur_L1_refl_rank_fold (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (r : ℤ) (hr : ¬ (p : ℤ) ∣ 2 * r) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hB : Bulk v (Conf.ofFamilyRefl F n) p r) (hB' : Bulk v (Conf.ofFamilyRefl F n) p (-r))
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (lin ((F.fold.datum n ((p : ℚ) / n) ((r : ℚ) / n)).netOrder - F.J)
        (min h (∑ a ∈ (Conf.ofFamilyRefl F n).cls p r, (Conf.ofFamilyRefl F n).poleOrd a)))
      (F.reflMat n p r Ω h) := by
  rw [← sum_cls_poleOrd_fold' F hn p r]
  have := ur_L1_refl_rank F.fold hF F.fold_hpos hn hp r hr Ω h (bulk_fold F hn hB)
    (bulk_fold F hn hB') hΩ hc
  rwa [NodeFamily.reflMat_fold F hn] at this

/-- **Row L1 at the ramified class `0`, for every reflected family** (`ur_L1_ramified` without `hpos`). -/
theorem ur_L1_ramified_fold (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (Ω : ℤ → ℕ → K) (h : ℕ) (hB : Bulk v (Conf.ofFamilyRefl F n) p 0)
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (lin4 (F.fold.n0 n p - F.J) h) (F.reflMatRam n p Ω h) := by
  have := ur_L1_ramified_of_trunc F.fold hF F.fold_hpos hn hp Ω h (bulk_fold F hn hB) hΩ hc
  rwa [NodeFamily.reflMatRam_fold F hn] at this

theorem ur_L1_ramified_trunc_fold (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) (Ω : ℤ → ℕ → K) (h : ℕ) (hB : Bulk v (Conf.ofFamilyRefl F n) p 0)
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (lin4 (F.fold.n0 n p - F.J) (min h (F.fold.ramDim n p))) (F.reflMatRam n p Ω h) := by
  have := ur_L1_ramified_trunc F.fold hF F.fold_hpos hn hp Ω h (bulk_fold F hn hB) hΩ hc
  rwa [NodeFamily.reflMatRam_fold F hn] at this

theorem ur_L1_ramified_rank_fold (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (Ω : ℤ → ℕ → K) (h : ℕ) (hB : Bulk v (Conf.ofFamilyRefl F n) p 0)
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (lin4 (F.fold.n0 n p - F.J) (min h (((Conf.ofFamilyRefl F n).poleOrd 0 + 1) / 2 +
      ∑ a ∈ ((Conf.ofFamilyRefl F n).cls p 0).filter (fun a => 0 < a),
        (Conf.ofFamilyRefl F n).poleOrd a))) (F.reflMatRam n p Ω h) := by
  have e1 : (Conf.ofFamilyRefl F.fold n).poleOrd 0 = (Conf.ofFamilyRefl F n).poleOrd 0 := by
    simp [Conf.poleOrd, Conf.ofFamilyRefl_fold_ord F hn 0]
  have e2 := sum_cls_poleOrd_fold F hn p 0 (fun a => 0 < a)
  have := ur_L1_ramified_rank F.fold hF F.fold_hpos hn hp Ω h (bulk_fold F hn hB) hΩ hc
  rw [e1, e2, NodeFamily.reflMatRam_fold F hn] at this
  exact this

end Corollaries

end

end CatalanCore.Uniform.Content.Generic.UR
