module

public import CatalanCore.Uniform.Content.Generic.UR.Decomp
public import CatalanCore.Uniform.Content.Generic.UR.Classes
public import CatalanCore.Uniform.Content.Generic.UR.Rungs

@[expose] public section

/-!
# The class form of a node family (the real object behind `δ(C)`)

`Conf.ofFamilyPos F n` is the weight `R(t) = ∏ (t − j)^{profile(j/n)}` of the node family `F` at scale `n`:
the integer positions `j` with `j/n` in the support, with the net order `F.profile (j/n)`.  Its p-classes
are the residue classes mod `p` of the lattice index, which are the classes `Cls1 (r/n) (p/n)` of
`UR/Classes` (`mem_Cls1_div_iff`).  `netC_ofFamily`: the net order of the class equals the net order of
the local datum `δ(C)` (`NodeDatum.netOrder`), so the rung `e = N_C − J` is read from `δ(C)`.

`NodeFamily.classMat` is the class Hankel matrix of the family on the test space of size `h`
(`ℒ_C (X^{r+s})`, jet order `F.J`, coefficients `z^j χ(j mod q)` of the family).
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset
open scoped Classical

noncomputable section

/-- The start `k₀` of the family at scale `n` (spec C2): `⌊n A₀⌋ + 1` if a start `A₀` is given, `0` if
there is none.  (`start = none` is **not** `start = some 0`: the former sums from `k₀ = 0`, the latter
from `1`.) -/
def NodeFamily.k0 (F : NodeFamily) (n : ℕ) : ℤ :=
  match F.start with
  | some A0 => ⌊(n : ℚ) * A0⌋ + 1
  | none => 0

/-- The weight of a node family at scale `n`: integer positions `j` with `j/n` in the support (the
lattice indices of the windows) and orders `profile (j/n)`.  The window of the point `j` (of the
negated configuration: the pole `a = −j`) is `N = k₀ − 1 + j`, i.e. `⌊nA₀⌋ + j` if started and `j − 1`
if not (spec C2). -/
def Conf.ofFamilyPos (F : NodeFamily) (n : ℕ) : Conf where
  pts := F.segments.toFinset.biUnion fun s => Finset.Ioc ⌊(n : ℚ) * s.lo⌋ ⌊(n : ℚ) * s.hi⌋
  ord j := F.profile ((j : ℚ) / n)
  win j := (F.k0 n - 1 + j).toNat

lemma Conf.mem_pts_ofFamilyPos (F : NodeFamily) {n : ℕ} (hn : 0 < n) (j : ℤ) :
    j ∈ (Conf.ofFamilyPos F n).pts ↔ ((j : ℚ) / n) ∈ F.support := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  simp only [Conf.ofFamilyPos, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_Ioc, NodeFamily.support,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    refine ⟨s, hs, ?_, ?_⟩
    · rw [lt_div_iff₀ hn']
      have := Int.floor_lt.mp h1
      linarith
    · rw [div_le_iff₀ hn']
      have := Int.le_floor.mp h2
      linarith
  · rintro ⟨s, hs, h1, h2⟩
    refine ⟨s, hs, ?_, ?_⟩
    · rw [Int.floor_lt]
      rw [lt_div_iff₀ hn'] at h1
      linarith
    · rw [Int.le_floor]
      rw [div_le_iff₀ hn'] at h2
      linarith

/-- Negation of the positions: the point `a` of `conf.neg` is `−a` (poles to the left of the summation
start, F1 §1). -/
def Conf.neg (conf : Conf) : Conf where
  pts := conf.pts.map (Equiv.neg ℤ).toEmbedding
  ord a := conf.ord (-a)
  win a := conf.win (-a)

lemma Conf.mem_neg_pts (conf : Conf) (a : ℤ) : a ∈ conf.neg.pts ↔ -a ∈ conf.pts := by
  simp [Conf.neg, Finset.mem_map_equiv]

lemma Conf.cls_neg (conf : Conf) (p : ℕ) (ρ : ℤ) :
    conf.neg.cls p (-ρ) = (conf.cls p ρ).map (Equiv.neg ℤ).toEmbedding := by
  ext b
  simp only [Conf.cls, Finset.mem_filter, Finset.mem_map_equiv, Conf.mem_neg_pts]
  simp only [Equiv.neg_symm, Equiv.neg_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at h2 ⊢
    have : (-b - ρ) = -(b - (-ρ)) := by ring
    rw [this, ← Int.dvd_iff_emod_eq_zero, dvd_neg, Int.dvd_iff_emod_eq_zero]
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at h2 ⊢
    have : (b - (-ρ)) = -(-b - ρ) := by ring
    rw [this, ← Int.dvd_iff_emod_eq_zero, dvd_neg, Int.dvd_iff_emod_eq_zero]
    exact h2

lemma Conf.netC_neg (conf : Conf) (p : ℕ) (ρ : ℤ) : conf.neg.netC p (-ρ) = conf.netC p ρ := by
  unfold Conf.netC
  rw [Conf.cls_neg, Finset.sum_map]
  exact Finset.sum_congr rfl fun x _ => by simp [Conf.neg]

/-- The weight of a node family at scale `n` in the coordinates of F1: the poles lie at the integers
`a = −j`, `j/n` in the support, with the order `profile (j/n)`, and the window of `a` is the number of
integers between `a` and the start `⌈n A₀⌉` (`0` if the family has no start). -/
def Conf.ofFamily (F : NodeFamily) (n : ℕ) : Conf := (Conf.ofFamilyPos F n).neg

/-- The coefficient of the point `j` of a family: `z^j χ(j mod q)` (as an element of `K`). -/
def NodeFamily.coefZ (F : NodeFamily) (n : ℕ) (K : Type*) [Field K] : ℤ → K :=
  fun j => ((F.coeffAt n ((j : ℚ) / n) : ℚ) : K)

/-- The class Hankel matrix of the node family `F` at scale `n`, prime `p` and class `r mod p`
(`β = r/n`), on the test space of size `h`, for general pole constants `Ω`: `(ℒ_C (X^{a+b}))_{a,b<h}`. -/
def NodeFamily.classMatΩ (F : NodeFamily) (n p : ℕ) (r : ℤ) {K : Type*} [Field K] (Ω : ℤ → ℕ → K)
    (h : ℕ) : Matrix (Fin h) (Fin h) K :=
  gramG (classFormG (Conf.ofFamily F n) F.J Ω (F.coefZ n K) p (-r)) (monoFam K h)

/-- The class Hankel matrix for the twist constants `Ω a s = c(a) Λ_s` (the one-sided geometric sum). -/
def NodeFamily.classMat (F : NodeFamily) (n p : ℕ) (r : ℤ) {K : Type*} [Field K] (Λ : ℕ → K) (h : ℕ) :
    Matrix (Fin h) (Fin h) K :=
  F.classMatΩ n p r (Omega.twist (F.coefZ n K) Λ) h

lemma profile_eq_zero_of_notMem (F : NodeFamily) {y : ℚ} (hy : y ∉ F.support) : F.profile y = 0 := by
  unfold NodeFamily.profile NodeFamily.zprof NodeFamily.pprof
  have h1 : ∀ s ∈ F.segments, ¬ (s.lo < y ∧ y ≤ s.hi) := fun s hs h => hy ⟨s, hs, h⟩
  have h2 : (F.segments.map (fun s => if (s.lo < y ∧ y ≤ s.hi) ∧ 0 < s.order then s.order else 0)).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
    simp [h1 s hs]
  have h3 : (F.segments.map (fun s => if (s.lo < y ∧ y ≤ s.hi) ∧ s.order < 0 then -s.order else 0)).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
    simp [h1 s hs]
  rw [h2, h3]; simp

/-- **A class sum over the lattice points is the sum over the class nodes** (any `f` vanishing off the
support): `Σ_{j ∈ C} f (j/n) = Σ_{y ∈ classNodes} f y`. -/
theorem sum_class_ofFamilyPos (F : NodeFamily) (hF : F.reflection = false) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (r : ℤ) (f : ℚ → ℤ) (hf : ∀ y, y ∉ F.support → f y = 0) :
    ∑ j ∈ (Conf.ofFamilyPos F n).cls p r, f ((j : ℚ) / n) =
      ∑ y ∈ F.classNodes (show (0 : ℚ) < (p : ℚ) / n by
          have : (0 : ℚ) < n := by exact_mod_cast hn
          have : (0 : ℚ) < p := by exact_mod_cast hp
          positivity) (rep1 ((p : ℚ) / n) ((r : ℚ) / n)), f y := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : (0 : ℚ) < (p : ℚ) / n := by
    have : (0 : ℚ) < p := by exact_mod_cast hp
    positivity
  set x : ℚ := (p : ℚ) / n with hxdef
  set b : ℚ := rep1 x ((r : ℚ) / n) with hb
  have hcls : ∀ j : ℤ, j ∈ (Conf.ofFamilyPos F n).cls p r ↔
      j ∈ (Conf.ofFamilyPos F n).pts ∧ (p : ℤ) ∣ j - r := by
    intro j
    rw [Conf.mem_cls]
    refine and_congr_right fun _ => ?_
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]
  have hclsb : ∀ y : ℚ, y ∈ Cls F.reflection b x ↔ y ∈ Cls1 ((r : ℚ) / n) x := by
    intro y
    have hbb : rep1 x b = rep1 x ((r : ℚ) / n) := by
      rw [hb]; exact rep1_of_mem hx (rep1_nonneg hx _) (rep1_lt hx _)
    rw [hF, Cls_false, mem_Cls1_iff hx y b, mem_Cls1_iff hx y ((r : ℚ) / n), hbb]
  set T : Finset ℚ := ((Conf.ofFamilyPos F n).cls p r).image (fun j : ℤ => (j : ℚ) / n) with hT
  have hinj : Function.Injective (fun j : ℤ => (j : ℚ) / n) := by
    intro j j' h
    have := (div_left_inj' hn'.ne').mp h
    exact_mod_cast this
  have h1 : ∑ j ∈ (Conf.ofFamilyPos F n).cls p r, f ((j : ℚ) / n) = ∑ y ∈ T, f y := by
    rw [hT, Finset.sum_image (fun a _ c _ h => hinj h)]
  have hsub : T ⊆ F.classNodes hx b := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hjp, hjd⟩ := (hcls j).mp hj
    have hsup := (Conf.mem_pts_ofFamilyPos F hn j).mp hjp
    obtain ⟨w, hw, hw1, hw2⟩ := F.exists_window_of_mem_support hsup
    rw [NodeFamily.mem_classNodes]
    refine ⟨w, hw, (hclsb _).mpr ((mem_Cls1_div_iff hn hp r j).mpr hjd), hw1, hw2⟩
  have hzero : ∀ y ∈ F.classNodes hx b, y ∉ T → f y = 0 := by
    intro y hy hyT
    apply hf
    intro hsup
    apply hyT
    obtain ⟨w, hw, hycls, -, -⟩ := (NodeFamily.mem_classNodes F hx b y).mp hy
    obtain ⟨k, hk⟩ := (hclsb y).mp hycls
    have hy' : y = ((r + (p : ℤ) * k : ℤ) : ℚ) / n := by
      rw [hk, hxdef]; push_cast; field_simp
    have hjp : (r + (p : ℤ) * k) ∈ (Conf.ofFamilyPos F n).pts := by
      rw [Conf.mem_pts_ofFamilyPos F hn, ← hy']; exact hsup
    refine Finset.mem_image.mpr ⟨r + (p : ℤ) * k, (hcls _).mpr ⟨hjp, ⟨k, by ring⟩⟩, hy'.symm⟩
  rw [h1]
  exact Finset.sum_subset hsub hzero

/-- **The net order of the class equals the net order of the datum `δ(C)`.** -/
theorem netC_ofFamilyPos (F : NodeFamily) (hF : F.reflection = false) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (r : ℤ) :
    (Conf.ofFamilyPos F n).netC p r = (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).netOrder := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : (0 : ℚ) < (p : ℚ) / n := by
    have : (0 : ℚ) < p := by exact_mod_cast hp
    positivity
  set x : ℚ := (p : ℚ) / n with hxdef
  set b : ℚ := rep1 x ((r : ℚ) / n) with hb
  have hdat : F.datum n x ((r : ℚ) / n) = F.datumAt n x b := by
    simp [NodeFamily.datum, rep, hF, hb]
  rw [hdat, NodeDatum.netOrder_eq_sum, NodeFamily.orderList_datumAt F hx n b]
  have hsum : ((((F.classNodes hx b).sort (· ≤ ·)).map F.profile).sum) =
      ∑ y ∈ F.classNodes hx b, F.profile y := by
    rw [(List.Perm.map F.profile (Finset.sort_perm_toList (F.classNodes hx b) (· ≤ ·))).sum_eq,
      Finset.sum_map_toList]
  rw [hsum]
  exact sum_class_ofFamilyPos F hF hn hp r F.profile (fun y hy => profile_eq_zero_of_notMem F hy)

/-- **The net order of the class equals the net order of the datum `δ(C)`** (class `r/n` of the datum,
class `−r` of the positions `a = −j`). -/
theorem netC_ofFamily (F : NodeFamily) (hF : F.reflection = false) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (r : ℤ) :
    (Conf.ofFamily F n).netC p (-r) = (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).netOrder := by
  unfold Conf.ofFamily
  rw [Conf.netC_neg]
  exact netC_ofFamilyPos F hF hn hp r


/-! ### The start: the (RS) invariant "every pole is left of `k₀`" and the dead classes (spec C2) -/

/-- **The (RS) invariant** of a configuration with the summation start `k₀`: the window of every point is
`N_a = k₀ − 1 − a` (the integers strictly between `a` and `k₀`), and every pole lies left of `k₀`
([F1] §1: the sum starts to the right of every pole). -/
def Conf.StartOK (conf : Conf) (k₀ : ℤ) : Prop :=
  (∀ a, conf.win a = (k₀ - 1 - a).toNat) ∧ ∀ a ∈ conf.pts, conf.ord a < 0 → a < k₀

/-- The family-side hypothesis behind the invariant: every pole node `y` has `y + A₀ ≥ 0` (a started
family), resp. `y > 0` (no start, `k₀ = 0`). -/
def NodeFamily.PolesLeft (F : NodeFamily) : Prop :=
  match F.start with
  | some A0 => ∀ y ∈ F.poleSupport, 0 ≤ y + A0
  | none => ∀ y ∈ F.poleSupport, 0 < y

lemma NodeFamily.zprof_nonneg (F : NodeFamily) (y : ℚ) : 0 ≤ F.zprof y := by
  unfold NodeFamily.zprof
  apply List.sum_nonneg
  intro z hz
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hz
  split_ifs with h
  · exact h.2.le
  · exact le_rfl

/-- A net pole is a point of a pole segment. -/
lemma NodeFamily.mem_poleSupport_of_profile_neg (F : NodeFamily) {y : ℚ} (h : F.profile y < 0) :
    y ∈ F.poleSupport := by
  by_contra hy
  have hp : F.pprof y = 0 := by
    unfold NodeFamily.pprof
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
    split_ifs with hh
    · exact absurd ⟨s, hs, hh.2, hh.1.1, hh.1.2⟩ hy
    · rfl
  have := F.zprof_nonneg y
  unfold NodeFamily.profile at h
  omega

lemma Conf.ofFamily_win (F : NodeFamily) (n : ℕ) (a : ℤ) :
    (Conf.ofFamily F n).win a = (F.k0 n - 1 - a).toNat := by
  show (F.k0 n - 1 + -a).toNat = _
  congr 1

lemma Conf.mem_pts_ofFamily (F : NodeFamily) {n : ℕ} (hn : 0 < n) (a : ℤ) :
    a ∈ (Conf.ofFamily F n).pts ↔ (((-a : ℤ) : ℚ) / n) ∈ F.support := by
  unfold Conf.ofFamily
  rw [Conf.mem_neg_pts, Conf.mem_pts_ofFamilyPos F hn]

lemma Conf.ord_ofFamily (F : NodeFamily) (n : ℕ) (a : ℤ) :
    (Conf.ofFamily F n).ord a = F.profile (((-a : ℤ) : ℚ) / n) := rfl

/-- **The (RS) invariant holds for a family whose poles are left of its start.** -/
theorem Conf.ofFamily_startOK (F : NodeFamily) {n : ℕ} (hn : 0 < n) (hPL : F.PolesLeft) :
    (Conf.ofFamily F n).StartOK (F.k0 n) := by
  refine ⟨Conf.ofFamily_win F n, fun a _ ha => ?_⟩
  rw [Conf.ord_ofFamily] at ha
  have hy := F.mem_poleSupport_of_profile_neg ha
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  unfold NodeFamily.PolesLeft at hPL
  unfold NodeFamily.k0
  cases hs : F.start with
  | none =>
    rw [hs] at hPL
    have h := hPL _ hy
    have : (0 : ℚ) < ((-a : ℤ) : ℚ) := by
      by_contra hh
      push_neg at hh
      have : ((-a : ℤ) : ℚ) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hh hn'.le
      linarith
    have : (0 : ℤ) < -a := by exact_mod_cast this
    simp only
    omega
  | some A0 =>
    rw [hs] at hPL
    have h := hPL _ hy
    have h2 : (a : ℚ) ≤ n * A0 := by
      have h3 : 0 ≤ ((-a : ℤ) : ℚ) + n * A0 := by
        have := mul_nonneg hn'.le h
        have e : (n : ℚ) * (((-a : ℤ) : ℚ) / n + A0) = ((-a : ℤ) : ℚ) + n * A0 := by
          field_simp
        linarith
      push_cast at h3
      linarith
    have h4 : a ≤ ⌊(n : ℚ) * A0⌋ := Int.le_floor.mpr h2
    simp only
    omega

/-- The window `(⌊nA₀⌋ + j)₊ < p` iff `j/n + A₀ < p/n`: the window of the pole `−j` is shorter than the
modulus (the class is dead at this pole). -/
lemma win_lt_iff {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (A0 : ℚ) (j : ℤ) :
    (⌊(n : ℚ) * A0⌋ + j).toNat < p ↔ (j : ℚ) / n + A0 < (p : ℚ) / n := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have h1 : (⌊(n : ℚ) * A0⌋ + j).toNat < p ↔ ⌊(n : ℚ) * A0⌋ + j < p := by omega
  have h2 : ⌊(n : ℚ) * A0⌋ + j = ⌊(n : ℚ) * A0 + (j : ℚ)⌋ := (Int.floor_add_intCast _ _).symm
  rw [h1, h2, Int.floor_lt]
  push_cast
  have e : (j : ℚ) / n + A0 < (p : ℚ) / n ↔ (n : ℚ) * A0 + j < p := by
    constructor
    · intro h
      have := (mul_lt_mul_iff_right₀ hn').mpr h
      have e : (n : ℚ) * ((j : ℚ) / n + A0) = j + n * A0 := by
        first | (field_simp; done) | (field_simp; ring)
      have e3 : (n : ℚ) * ((p : ℚ) / n) = p := by
        first | (field_simp; done) | (field_simp; ring)
      rw [e, e3] at this
      linarith
    · intro h
      have e : (n : ℚ) * ((j : ℚ) / n + A0) = j + n * A0 := by
        first | (field_simp; done) | (field_simp; ring)
      have e3 : (n : ℚ) * ((p : ℚ) / n) = p := by
        first | (field_simp; done) | (field_simp; ring)
      exact (mul_lt_mul_iff_right₀ hn').mp (by rw [e, e3]; linarith)
  exact e.symm

lemma Conf.win_ofFamily_lt_iff (F : NodeFamily) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {A0 : ℚ}
    (hs : F.start = some A0) (j : ℤ) :
    (Conf.ofFamily F n).win (-j) < p ↔ (j : ℚ) / n + A0 < (p : ℚ) / n := by
  rw [Conf.ofFamily_win]
  unfold NodeFamily.k0
  rw [hs]
  simp only
  have := win_lt_iff hn hp A0 j
  rw [← this]
  congr 2
  ring

lemma Conf.mem_cls_ofFamily_iff (F : NodeFamily) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r j : ℤ) :
    (-j) ∈ (Conf.ofFamily F n).cls p (-r) ↔
      ((j : ℚ) / n) ∈ F.support ∧ ((j : ℚ) / n) ∈ Cls1 ((r : ℚ) / n) ((p : ℚ) / n) := by
  rw [Conf.mem_cls, Conf.mem_pts_ofFamily F hn, mem_Cls1_div_iff hn hp]
  simp only [neg_neg]
  refine and_congr_right fun _ => ?_
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  have : -j - -r = -(j - r) := by ring
  rw [this, dvd_neg]

/-- **Dead ⇒ every pole window is shorter than `p`** (no hypothesis on the profile).  Consistency of
the start with `deadProp_iff_geometric` (spec C2), direction `DeadProp → win < p`. -/
theorem NodeFamily.dead_win_of_dead (F : NodeFamily) (hF : F.reflection = false) {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) (r : ℤ) (hd : F.DeadProp ((p : ℚ) / n) ((r : ℚ) / n)) :
    ∃ A0, F.start = some A0 ∧ ∀ a ∈ (Conf.ofFamily F n).cls p (-r),
      (Conf.ofFamily F n).ord a < 0 → (Conf.ofFamily F n).win a < p := by
  have hx : (0 : ℚ) < (p : ℚ) / n := by
    have : (0 : ℚ) < p := by exact_mod_cast hp
    have : (0 : ℚ) < n := by exact_mod_cast hn
    positivity
  obtain ⟨A0, hs, h⟩ := (NodeFamily.deadProp_iff_geometric F hx).mp hd
  rw [hF, Cls_false] at h
  refine ⟨A0, hs, fun a ha hord => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, a = -j := ⟨-a, by ring⟩
  obtain ⟨_, hcl⟩ := (Conf.mem_cls_ofFamily_iff F hn hp r j).mp ha
  rw [Conf.win_ofFamily_lt_iff F hn hp hs]
  rw [Conf.ord_ofFamily] at hord
  simp only [neg_neg] at hord
  exact h _ ⟨hcl, F.mem_poleSupport_of_profile_neg hord⟩

/-- **Every pole window shorter than `p` ⇒ dead**, for a family whose pole-segment points are net poles
(`hnc`: no zero segment cancels a pole segment). -/
theorem NodeFamily.dead_of_win (F : NodeFamily) (hF : F.reflection = false) {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hnc : ∀ y ∈ F.poleSupport, F.profile y < 0) (r : ℤ) {A0 : ℚ}
    (hs : F.start = some A0)
    (h : ∀ a ∈ (Conf.ofFamily F n).cls p (-r),
      (Conf.ofFamily F n).ord a < 0 → (Conf.ofFamily F n).win a < p) :
    F.DeadProp ((p : ℚ) / n) ((r : ℚ) / n) := by
  have hx : (0 : ℚ) < (p : ℚ) / n := by
    have : (0 : ℚ) < p := by exact_mod_cast hp
    have : (0 : ℚ) < n := by exact_mod_cast hn
    positivity
  rw [NodeFamily.deadProp_iff_geometric F hx]
  refine ⟨A0, hs, ?_⟩
  rw [hF, Cls_false]
  intro y ⟨hy, hpole⟩
  obtain ⟨k, hk'⟩ := hy
  set j : ℤ := r + (p : ℤ) * k with hj
  have hyj : y = (j : ℚ) / n := by
    rw [hk', hj]; push_cast; field_simp
  have hsup : y ∈ F.support := by
    obtain ⟨s, hs', _, h1, h2⟩ := hpole
    exact ⟨s, hs', h1, h2⟩
  rw [hyj] at hsup hpole ⊢
  have hcl : ((j : ℚ) / n) ∈ Cls1 ((r : ℚ) / n) ((p : ℚ) / n) := by
    rw [← hyj]; exact ⟨k, hk'⟩
  have := h (-j) ((Conf.mem_cls_ofFamily_iff F hn hp r j).mpr ⟨hsup, hcl⟩)
    (by rw [Conf.ord_ofFamily]; simpa using hnc _ hpole)
  exact (Conf.win_ofFamily_lt_iff F hn hp hs j).mp this

/-- **Dead ⇔ every pole window is shorter than `p`** (consistency of the start with
`deadProp_iff_geometric`).  `hnc` is needed only for `⇐`. -/
theorem NodeFamily.dead_iff_win (F : NodeFamily) (hF : F.reflection = false) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (hnc : ∀ y ∈ F.poleSupport, F.profile y < 0) (r : ℤ) :
    F.DeadProp ((p : ℚ) / n) ((r : ℚ) / n) ↔
      ∃ A0, F.start = some A0 ∧ ∀ a ∈ (Conf.ofFamily F n).cls p (-r),
        (Conf.ofFamily F n).ord a < 0 → (Conf.ofFamily F n).win a < p :=
  ⟨F.dead_win_of_dead hF hn hp r, fun ⟨_, hs, h⟩ => F.dead_of_win hF hn hp hnc r hs h⟩

end

end CatalanCore.Uniform.Content.Generic.UR
