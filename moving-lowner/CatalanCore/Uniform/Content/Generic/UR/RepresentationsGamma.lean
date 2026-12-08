module

public import CatalanCore.Uniform.Content.Generic.UR.Representations
public import CatalanCore.Uniform.Content.Generic.HOL.Dict

@[expose] public section

/-!
# G-a(1) for Gamma products (ledger entry C01): the form depends on the runs only through the profile

A Gamma product `∏ [Γ(k + a₀ n + 1)/Γ(k + b₀ n + 1)]^mult` compiles (HOL/Dict) to the node family of its
runs.  A permutation of the numerator (or denominator) Gamma points **re-pairs** the runs, so it changes the
list of segments, not only its order.  What it preserves is the net order `profile` (the signed order of a
run is `mult · ([y ≤ a₀] − [y ≤ b₀])`).  The construction form is a function of the profile alone: the
points of order zero contribute nothing to the local forms, to the regular factors `Ureg` or to the
polynomial part.  This gives `constructionForm_of_profile` and, for split descriptions, the
`Representation` of kind `.orbit` of a re-pairing of the runs (`SplitScheme.repairRep`).
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset
open CatalanCore.Uniform.Content.Generic.HOL

noncomputable section

section Congr

variable {K : Type*} [Field K]

lemma facPow_zero (δ : K) : facPow δ 0 = 1 := by simp [facPow]

/-- `Ureg` only sees the points of nonzero order. -/
lemma Conf.Ureg_eq_filter (conf : Conf) (a : ℤ) :
    conf.Ureg (K := K) a =
      ∏ b ∈ (conf.pts.filter fun b => conf.ord b ≠ 0).erase a, facPow (((a - b : ℤ)) : K) (conf.ord b) := by
  unfold Conf.Ureg
  rw [← Finset.filter_erase]
  exact (Finset.prod_filter_of_ne (fun x _ hx => by
    intro h0; apply hx; rw [h0, facPow_zero])).symm

lemma Conf.readJet_zero_of_ord (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (a : ℤ)
    (h : conf.ord a = 0) : conf.readJet J Ω c a = 0 := by
  simp [Conf.readJet, Conf.poleOrd, h, readJetU]

lemma pointFormG_eq_filter (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) :
    pointFormG conf J Ω c =
      formG (conf.pts.filter fun b => conf.ord b ≠ 0) (conf.readJet J Ω c) := by
  unfold pointFormG formG
  refine (Finset.sum_filter_of_ne (fun x _ hx => ?_)).symm
  intro h0
  apply hx
  rw [Conf.readJet_zero_of_ord conf J Ω c x h0, LinearMap.zero_comp]

/-- The data a form reads: orders, windows and the points of nonzero order. -/
structure Conf.SameNZ (c1 c2 : Conf) : Prop where
  ord : ∀ a, c1.ord a = c2.ord a
  win : ∀ a, c1.win a = c2.win a
  fil : c1.pts.filter (fun b => c1.ord b ≠ 0) = c2.pts.filter (fun b => c2.ord b ≠ 0)

lemma Conf.readJet_sameNZ {c1 c2 : Conf} (h : Conf.SameNZ c1 c2) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K)
    (a : ℤ) : c1.readJet J Ω c a = c2.readJet J Ω c a := by
  unfold Conf.readJet
  have hp : c1.poleOrd a = c2.poleOrd a := by simp [Conf.poleOrd, h.ord a]
  have hu : c1.Ureg (K := K) a = c2.Ureg a := by
    rw [Conf.Ureg_eq_filter, Conf.Ureg_eq_filter, h.fil]
    exact Finset.prod_congr rfl fun b _ => by rw [h.ord b]
  rw [hp, hu, h.win a]

theorem pointFormG_congr {c1 c2 : Conf} (h : Conf.SameNZ c1 c2) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) :
    pointFormG c1 J Ω c = pointFormG c2 J Ω c := by
  rw [pointFormG_eq_filter, pointFormG_eq_filter, h.fil]
  have : c1.readJet J Ω c = c2.readJet J Ω c := funext fun a => Conf.readJet_sameNZ h J Ω c a
  rw [this]

lemma Conf.num_congr {c1 c2 : Conf} (h : Conf.SameNZ c1 c2) : c1.num (K := K) = c2.num := by
  have e : ∀ conf : Conf, conf.num (K := K) =
      ∏ b ∈ conf.pts.filter (fun b => conf.ord b ≠ 0), (Polynomial.X - Polynomial.C (b : K)) ^ (conf.ord b).toNat := by
    intro conf
    unfold Conf.num
    exact (Finset.prod_filter_of_ne (fun x _ hx => by intro h0; apply hx; simp [h0])).symm
  rw [e c1, e c2, h.fil]
  exact Finset.prod_congr rfl fun b _ => by rw [h.ord b]

lemma Conf.den_congr {c1 c2 : Conf} (h : Conf.SameNZ c1 c2) : c1.den (K := K) = c2.den := by
  have e : ∀ conf : Conf, conf.den (K := K) =
      ∏ b ∈ conf.pts.filter (fun b => conf.ord b ≠ 0),
        (Polynomial.X - Polynomial.C (b : K)) ^ (-(conf.ord b)).toNat := by
    intro conf
    unfold Conf.den
    exact (Finset.prod_filter_of_ne (fun x _ hx => by intro h0; apply hx; simp [h0])).symm
  rw [e c1, e c2, h.fil]
  exact Finset.prod_congr rfl fun b _ => by rw [h.ord b]

lemma Conf.poly_congr {c1 c2 : Conf} (h : Conf.SameNZ c1 c2) : c1.poly (K := K) = c2.poly := by
  refine LinearMap.ext fun g => ?_
  simp only [Conf.poly, LinearMap.coe_mk, AddHom.coe_mk, Conf.num_congr h, Conf.den_congr h]

theorem infForm_congr {c1 c2 : Conf} (h : Conf.SameNZ c1 c2) (kind : InfKind K) (J : ℕ) (k₀ : ℤ) :
    infForm kind J k₀ c1 = infForm kind J k₀ c2 := by
  unfold infForm
  rw [Conf.poly_congr h]

end Congr

/-! ### Families with the same profile -/

section Family

lemma Conf.SameNZ.of_cover {c1 c2 : Conf} (ho : ∀ a, c1.ord a = c2.ord a) (hw : ∀ a, c1.win a = c2.win a)
    (h1 : ∀ a, c1.ord a ≠ 0 → a ∈ c1.pts) (h2 : ∀ a, c2.ord a ≠ 0 → a ∈ c2.pts) :
    Conf.SameNZ c1 c2 where
  ord := ho
  win := hw
  fil := by
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h2 a (by rwa [← ho a]), by rwa [← ho a]⟩
    · rintro ⟨_, h⟩; exact ⟨h1 a (by rwa [ho a]), by rwa [ho a]⟩

lemma ofFamilyPos_cover (F : NodeFamily) {n : ℕ} (hn : 0 < n) (j : ℤ)
    (h : (Conf.ofFamilyPos F n).ord j ≠ 0) : j ∈ (Conf.ofFamilyPos F n).pts := by
  rw [Conf.mem_pts_ofFamilyPos F hn]
  by_contra hj
  exact h (profile_eq_zero_of_notMem F hj)

lemma ofFamily_cover (F : NodeFamily) {n : ℕ} (hn : 0 < n) (a : ℤ)
    (h : (Conf.ofFamily F n).ord a ≠ 0) : a ∈ (Conf.ofFamily F n).pts := by
  unfold Conf.ofFamily at h ⊢
  rw [Conf.mem_neg_pts]
  exact ofFamilyPos_cover F hn (-a) h

lemma ofFamilyRefl_cover (F : NodeFamily) {n : ℕ} (hn : 0 < n) (a : ℤ)
    (h : (Conf.ofFamilyRefl F n).ord a ≠ 0) : a ∈ (Conf.ofFamilyRefl F n).pts := by
  unfold Conf.ofFamilyRefl at h ⊢
  simp only [Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.neg_apply] at h ⊢
  by_cases ha : a = 0
  · subst ha
    simp only [if_true] at h
    cases hc : F.centerOrder with
    | none => simp [hc] at h
    | some c => simp [hc]
  · simp only [ha, if_false] at h
    have hmem : ((|a| : ℤ) : ℚ) / n ∈ F.support := by
      by_contra hs
      apply h
      rw [Int.cast_abs] at hs
      exact profile_eq_zero_of_notMem F hs
    have hp : |a| ∈ (Conf.ofFamilyPos F n).pts := (Conf.mem_pts_ofFamilyPos F hn _).mpr hmem
    rcases abs_choice a with h' | h'
    · left; left; rw [h'] at hp; exact hp
    · left; right
      rw [h'] at hp
      exact ⟨-a, hp, by simp⟩

lemma Conf.SameNZ.refl (c : Conf) : Conf.SameNZ c c := ⟨fun _ => rfl, fun _ => rfl, rfl⟩

lemma Conf.SameNZ.of_pts {c1 c2 : Conf} (ho : ∀ a, c1.ord a = c2.ord a) (hw : ∀ a, c1.win a = c2.win a)
    (hp : c1.pts = c2.pts) : Conf.SameNZ c1 c2 where
  ord := ho
  win := hw
  fil := by
    rw [hp]
    ext a
    simp only [Finset.mem_filter, ho a]

lemma ofFamilyPos_pts_zero (F : NodeFamily) : (Conf.ofFamilyPos F 0).pts = ∅ := by
  ext j
  simp [Conf.ofFamilyPos]

/-- Two families with the same profile (and the same other data) have the same nonzero-order data. -/
theorem famConf_sameNZ (F : NodeFamily) (l : List Segment)
    (hprof : ∀ y, ({ F with segments := l } : NodeFamily).profile y = F.profile y) (n : ℕ) :
    Conf.SameNZ (({ F with segments := l } : NodeFamily).famConf n) (F.famConf n) := by
  by_cases hr : F.reflection = true
  · have hr' : ({ F with segments := l } : NodeFamily).reflection = true := hr
    simp only [NodeFamily.famConf, hr, hr', if_true]
    have ho : ∀ a, (Conf.ofFamilyRefl ({ F with segments := l } : NodeFamily) n).ord a =
        (Conf.ofFamilyRefl F n).ord a := by
      intro a
      simp only [Conf.ofFamilyRefl]
      split_ifs
      · rfl
      · exact hprof _
    have hw : ∀ a, (Conf.ofFamilyRefl ({ F with segments := l } : NodeFamily) n).win a =
        (Conf.ofFamilyRefl F n).win a := fun a => rfl
    by_cases hn : n = 0
    · subst hn
      refine Conf.SameNZ.of_pts ho hw ?_
      simp [Conf.ofFamilyRefl, ofFamilyPos_pts_zero]
    · exact Conf.SameNZ.of_cover ho hw (fun a => ofFamilyRefl_cover _ (Nat.pos_of_ne_zero hn) a)
        (fun a => ofFamilyRefl_cover _ (Nat.pos_of_ne_zero hn) a)
  · have hr' : ¬ ({ F with segments := l } : NodeFamily).reflection = true := hr
    simp only [NodeFamily.famConf, hr, hr', if_false]
    have ho : ∀ a, (Conf.ofFamily ({ F with segments := l } : NodeFamily) n).ord a =
        (Conf.ofFamily F n).ord a := fun a => hprof _
    have hw : ∀ a, (Conf.ofFamily ({ F with segments := l } : NodeFamily) n).win a =
        (Conf.ofFamily F n).win a := fun a => rfl
    by_cases hn : n = 0
    · subst hn
      refine Conf.SameNZ.of_pts ho hw ?_
      simp [Conf.ofFamily, Conf.neg, ofFamilyPos_pts_zero]
    · exact Conf.SameNZ.of_cover ho hw (fun a => ofFamily_cover _ (Nat.pos_of_ne_zero hn) a)
        (fun a => ofFamily_cover _ (Nat.pos_of_ne_zero hn) a)

/-- **The construction form depends on the Gamma runs only through the profile.** -/
theorem constructionForm_of_profile {K : Type*} [Field K] (F : NodeFamily) (l : List Segment)
    (hprof : ∀ y, ({ F with segments := l } : NodeFamily).profile y = F.profile y) (n : ℕ)
    (Ω : ℤ → ℕ → K) (kind : InfKind K) :
    ({ F with segments := l } : NodeFamily).constructionForm n Ω kind = F.constructionForm n Ω kind := by
  have h := famConf_sameNZ F l hprof n
  unfold NodeFamily.constructionForm
  rw [pointFormG_congr h, infForm_congr h]
  rfl

end Family

/-! ### Gamma runs: re-pairing numerators and denominators (G-a(1)) -/

section Runs

/-- The signed order of a run is `mult · ([y ≤ a₀] − [y ≤ b₀])`: it depends on the numerator and the
denominator position separately, not on their pairing. -/
lemma GammaFactor.signedOrder_eq (f : GammaFactor) (y : ℚ) :
    f.signedOrder y = (f.mult : ℤ) * ((if y ≤ f.a0 then 1 else 0) - (if y ≤ f.b0 then 1 else 0)) := by
  unfold GammaFactor.signedOrder
  by_cases h : f.b0 < f.a0
  · rw [if_pos h]
    by_cases h1 : y ≤ f.a0 <;> by_cases h2 : y ≤ f.b0
    · simp [h1, h2, not_lt.mpr h2]
    · simp [h1, h2, not_le.mp h2]
    · exfalso; exact h1 (le_trans h2 h.le)
    · simp [h1, h2]
  · rw [if_neg h]
    have h' : f.a0 ≤ f.b0 := not_lt.mp h
    by_cases h1 : y ≤ f.a0 <;> by_cases h2 : y ≤ f.b0
    · simp [h1, h2, not_lt.mpr h1]
    · exfalso; exact h2 (le_trans h1 h')
    · simp [h1, h2, not_le.mp h1]
    · simp [h1, h2]

/-- **Re-pairing**: exchanging the numerator slopes of two runs of equal multiplicity (equivalently the
denominator slopes) does not change the sum of the signed orders. -/
theorem repair_pair_sum (a1 b1 a2 b2 : ℚ) (m : ℕ) (y : ℚ) :
    ([(⟨a1, b1, m⟩ : GammaFactor), ⟨a2, b2, m⟩].map fun f => f.signedOrder y).sum =
      ([(⟨a2, b1, m⟩ : GammaFactor), ⟨a1, b2, m⟩].map fun f => f.signedOrder y).sum := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, GammaFactor.signedOrder_eq]
  ring

/-- The profile is the sum of the signed orders of the segments covering `y`. -/
lemma NodeFamily.profile_eq_sum_cov (F : NodeFamily) (y : ℚ) :
    F.profile y = (F.segments.map fun s => if s.lo < y ∧ y ≤ s.hi then s.order else 0).sum := by
  unfold NodeFamily.profile NodeFamily.zprof NodeFamily.pprof
  rw [list_sum_sub]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  by_cases hc : s.lo < y ∧ y ≤ s.hi
  · simp only [hc, true_and, if_true]
    split_ifs <;> omega
  · simp [hc]

lemma GammaFactor.cov_order_eq (f : GammaFactor) (y : ℚ) :
    (if f.segment.lo < y ∧ y ≤ f.segment.hi then f.segment.order else 0) = f.signedOrder y := by
  unfold GammaFactor.segment GammaFactor.signedOrder
  by_cases h : f.b0 < f.a0 <;> simp [h]

/-- **The profile of a split description is the sum of its runs' signed orders** (no hypothesis on the
runs: a run with `a₀ = b₀` or multiplicity `0` contributes `0`). -/
theorem _root_.CatalanCore.Uniform.Content.Generic.HOL.SplitScheme.profile_eq_all (S : SplitScheme)
    (y : ℚ) : S.family.profile y = (S.factors.map fun f => f.signedOrder y).sum := by
  rw [NodeFamily.profile_eq_sum_cov]
  simp only [SplitScheme.family, List.map_map]
  congr 1
  refine List.map_congr_left fun f _ => ?_
  exact GammaFactor.cov_order_eq f y

/-- The split description with the factor list replaced. -/
def _root_.CatalanCore.Uniform.Content.Generic.HOL.SplitScheme.withFactors (S : SplitScheme) (l : List GammaFactor) : SplitScheme :=
  { S with factors := l }

/-- **G-a(1) for Gamma runs.**  If the new runs have the same total signed order as the old ones (any
re-pairing of the numerator and denominator Gamma points), the construction form is unchanged. -/
theorem _root_.CatalanCore.Uniform.Content.Generic.HOL.SplitScheme.constructionForm_of_runs {K : Type*} [Field K] (S : SplitScheme) (l : List GammaFactor)
    (hsum : ∀ y, (l.map fun f => f.signedOrder y).sum = (S.factors.map fun f => f.signedOrder y).sum)
    (n : ℕ) (Ω : ℤ → ℕ → K) (kind : InfKind K) :
    (S.withFactors l).family.constructionForm n Ω kind = S.family.constructionForm n Ω kind := by
  have e : (S.withFactors l).family = ({ S.family with segments := l.map GammaFactor.segment } : NodeFamily) :=
    rfl
  rw [e]
  refine constructionForm_of_profile S.family _ (fun y => ?_) n Ω kind
  show (S.withFactors l).family.profile y = S.family.profile y
  rw [SplitScheme.profile_eq_all, SplitScheme.profile_eq_all]
  exact hsum y

/-- **Swapping the numerators of two adjacent runs** of equal multiplicity. -/
theorem _root_.CatalanCore.Uniform.Content.Generic.HOL.SplitScheme.constructionForm_swap {K : Type*} [Field K] (S : SplitScheme)
    (pre post : List GammaFactor) (a1 b1 a2 b2 : ℚ) (m : ℕ)
    (hfac : S.factors = pre ++ [⟨a1, b1, m⟩, ⟨a2, b2, m⟩] ++ post)
    (n : ℕ) (Ω : ℤ → ℕ → K) (kind : InfKind K) :
    (S.withFactors (pre ++ [⟨a2, b1, m⟩, ⟨a1, b2, m⟩] ++ post)).family.constructionForm n Ω kind =
      S.family.constructionForm n Ω kind := by
  refine S.constructionForm_of_runs _ (fun y => ?_) n Ω kind
  rw [hfac]
  simp only [List.map_append, List.sum_append]
  have := repair_pair_sum a1 b1 a2 b2 m y
  rw [this]

/-- **The orbit representation of a re-pairing of the Gamma runs** (kind `.orbit`), with scalar `s`
(the normaliser ratio `N(e)/N(σe)`).  Its image has the same construction form. -/
def _root_.CatalanCore.Uniform.Content.Generic.HOL.SplitScheme.repairRep (S : SplitScheme) (l : List GammaFactor) (s : ℕ → ℚ) :
    Representation S.compile where
  kind := .orbit
  image := (S.withFactors l).compile
  scalar := s

theorem _root_.CatalanCore.Uniform.Content.Generic.HOL.SplitScheme.repairRep_form {K : Type*} [Field K] (S : SplitScheme) (l : List GammaFactor) (s : ℕ → ℚ)
    (hsum : ∀ y, (l.map fun f => f.signedOrder y).sum = (S.factors.map fun f => f.signedOrder y).sum)
    (n : ℕ) (Ω : ℤ → ℕ → K) (kind : InfKind K) :
    ∀ F' ∈ (S.repairRep l s).image.families, ∀ F ∈ S.compile.families,
      F'.constructionForm n Ω kind = F.constructionForm n Ω kind := by
  intro F' hF' F hF
  have h1 : F' = (S.withFactors l).family := by
    simpa [SplitScheme.repairRep, SplitScheme.compile] using hF'
  have h2 : F = S.family := by simpa [SplitScheme.compile] using hF
  subst h1 h2
  exact S.constructionForm_of_runs l hsum n Ω kind

end Runs

end

end CatalanCore.Uniform.Content.Generic.UR
