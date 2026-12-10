module

public import CatalanCore.Uniform.Content.Generic.UR.RowL2Latt
public import CatalanCore.Uniform.Content.Generic.UR.RowL2Core

@[expose] public section

/-!
# Row L2, part 5: the parity guard of the datum gives the mirror symmetry of the class

`mirrorData_of_parity`: if the segments `(lo, hi]` with `lo ≥ 0` and `hi ≥ 0`, the family has a start
`A₀ > 0`, and the datum `δ(C)` of the y-class of the label `r/n` (`0 < r`, `2r < p`) satisfies `Parity`
(the level counts at every positive threshold, `lowCnt` included; [ADD] Prop A.1, [F1] Thm 3.1 (6)), then the weight of the reflected family is mirror symmetric about `M/2` on the x-class
`r`: `M = 2r − p` when all window counts are even (pair symmetry `σ ↦ −1 − σ`), `M = 2r` when all are odd
with even order at the label (symmetry `σ ↦ −σ`).  The points and orders of the class are symmetric, and
the windows `N_a = k₀ − 1 − a` of the mirror points agree with those of `−a` up to `⌊N/p⌋` (the start `A₀`
is a threshold).
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

noncomputable section

lemma nat_div_block {p : ℕ} (hp : 0 < p) {m u : ℤ} (hm : 0 ≤ m) (h1 : (p : ℤ) * m ≤ u)
    (h2 : u < (p : ℤ) * (m + 1)) : u.toNat / p = m.toNat := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have hu : 0 ≤ u := by
    have : (0 : ℤ) ≤ (p : ℤ) * (k : ℤ) := by positivity
    linarith
  have hlo : k * p ≤ u.toNat := by
    have := Int.toNat_of_nonneg hu
    zify
    rw [this]
    linarith
  have hhi : u.toNat < (k + 1) * p := by
    have := Int.toNat_of_nonneg hu
    zify
    rw [this]
    linarith
  rw [Nat.div_eq_of_lt_le hlo hhi]
  simp

lemma nat_div_eq_of_block {p : ℕ} (hp : 0 < p) (m u1 u2 : ℤ) (h1 : (p : ℤ) * m ≤ u1)
    (h2 : u1 < (p : ℤ) * (m + 1)) (h3 : (p : ℤ) * m ≤ u2) (h4 : u2 < (p : ℤ) * (m + 1)) :
    u1.toNat / p = u2.toNat / p := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  rcases lt_or_ge m 0 with hm | hm
  · have hm1 : (p : ℤ) * (m + 1) ≤ 0 := by nlinarith
    have e1 : u1.toNat = 0 := by omega
    have e2 : u2.toNat = 0 := by omega
    rw [e1, e2]
  · rw [nat_div_block hp hm h1 h2, nat_div_block hp hm h3 h4]

lemma abs_mirror_gen {n p : ℕ} {r : ℤ} (hn : 0 < n) (hp : 0 < p) {T : ℚ} {s : ℤ}
    (hD : Dm n p r T = Dp n p r T + s) (σ : ℤ) :
    |r + (p : ℤ) * σ| ≤ ⌊(n : ℚ) * T⌋ ↔ |r + (p : ℤ) * (-σ - s)| ≤ ⌊(n : ℚ) * T⌋ := by
  rw [abs_le_iff_sigma hn hp, abs_le_iff_sigma hn hp, hD]
  omega

/-- The mirror data of the x-class `r` of a reflected family from the parity of the datum. -/
theorem mirrorData_of_parity (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {r : ℤ} (hr0 : 0 < r) (hr2 : 2 * r < p)
    (hP : (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).Parity) :
    ∃ M : ℤ, MirrorData (Conf.ofFamilyRefl F n) p r M ∧
      (M = 2 * r - p ∨ (M = 2 * r ∧ F.profile ((r : ℚ) / n) % 2 = 0)) := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hx : (0 : ℚ) < (p : ℚ) / n := by positivity
  have hr0' : (0 : ℚ) < r := by exact_mod_cast hr0
  have hr2' : 2 * (r : ℚ) < p := by exact_mod_cast hr2
  have hβ0 : (0 : ℚ) ≤ (r : ℚ) / n := by positivity
  have hβx : (r : ℚ) / n ≤ ((p : ℚ) / n) / 2 := by
    rw [div_div, div_le_div_iff₀ hn' (by positivity)]
    nlinarith
  have hrmod : r % (p : ℤ) = r := Int.emod_eq_of_lt hr0.le (by omega)
  -- the datum of the label
  have hrep : rep F.reflection ((p : ℚ) / n) ((r : ℚ) / n) = (r : ℚ) / n := by
    rw [hF]
    exact rep2_of_mem hx hβ0 hβx
  have hd : F.datum n ((p : ℚ) / n) ((r : ℚ) / n) = F.datumAt n ((p : ℚ) / n) ((r : ℚ) / n) := by
    unfold NodeFamily.datum
    rw [hrep]
  rw [hd] at hP
  -- the class counts at the positive thresholds
  have hpar := count_parity_of_parity F n hF hx ((r : ℚ) / n) hP
  have hcount : ∀ T ∈ F.thresholdSet, 0 < T →
      ((classCount true ((r : ℚ) / n) ((p : ℚ) / n) 0 T : ℕ) : ℤ) =
        Dp n p r T + 1 + Dm n p r T :=
    fun T _ hT0 => classCount_true_Dpm hn hp hr0 hr2 hT0.le
  -- the two cases
  obtain ⟨s, hs, hD, hcase, hsd⟩ : ∃ s : ℤ, (s = 0 ∨ s = 1) ∧
      (∀ T ∈ F.thresholdSet, 0 < T → Dm n p r T = Dp n p r T + s) ∧
      (s = 1 ∨ (s = 0 ∧ F.profile ((r : ℚ) / n) % 2 = 0)) ∧
      (∀ δ ∈ (F.datumAt n ((p : ℚ) / n) ((r : ℚ) / n)).startPar, (δ : ℤ) = s) := by
    rcases hpar with ⟨hev, hsv⟩ | ⟨hodd, hsv, hb⟩
    · refine ⟨1, Or.inr rfl, fun T hT hT0 => ?_, Or.inl rfl, fun δ hδ => by simp [hsv δ hδ]⟩
      have h1 := hev T hT hT0
      have h2 := hcount T hT hT0
      have h3 := Dm_sub_Dp hn hp hr0 hr2 T
      omega
    · refine ⟨0, Or.inl rfl, fun T hT hT0 => ?_, Or.inr ⟨rfl, hb⟩,
        fun δ hδ => by simp [hsv δ hδ]⟩
      have h1 := hodd T hT hT0
      have h2 := hcount T hT hT0
      have h3 := Dm_sub_Dp hn hp hr0 hr2 T
      omega
  have hsplit : (2 * r - s * (p : ℤ) = 2 * r - p) ∨
      (2 * r - s * (p : ℤ) = 2 * r ∧ F.profile ((r : ℚ) / n) % 2 = 0) := by
    rcases hs with rfl | rfl
    · right
      refine ⟨by ring, ?_⟩
      rcases hcase with h | ⟨_, h⟩
      · omega
      · exact h
    · left
      ring
  have hcell : ∀ a : ℤ, a % (p : ℤ) = r % (p : ℤ) → a ≠ 0 →
      ∀ T ∈ F.thresholdSet,
        (((|a| : ℤ) : ℚ) / n ≤ T ↔ ((|2 * r - s * (p : ℤ) - a| : ℤ) : ℚ) / n ≤ T) := by
    intro a hmod ha0 T hT
    have hdvd : (p : ℤ) ∣ a - r := by
      have := (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hmod
      exact Int.dvd_of_emod_eq_zero this
    obtain ⟨σ, hσ⟩ := hdvd
    have ha : a = r + (p : ℤ) * σ := by linarith
    have hmir : 2 * r - s * (p : ℤ) - a = r + (p : ℤ) * (-σ - s) := by rw [ha]; ring
    rcases lt_trichotomy T 0 with hTneg | hT0 | hT0
    · have h1 : (0 : ℚ) ≤ (((|a| : ℤ) : ℚ)) / n := by positivity
      have h2 : (0 : ℚ) ≤ (((|2 * r - s * (p : ℤ) - a| : ℤ) : ℚ)) / n := by positivity
      constructor <;> intro h <;> linarith
    · subst hT0
      have h1 : (0 : ℚ) < (((|a| : ℤ) : ℚ)) / n :=
        div_pos (by exact_mod_cast abs_pos.mpr ha0) hn'
      have ha1 : 2 * r - s * (p : ℤ) - a ≠ 0 := by
        intro h
        rw [hmir] at h
        have hdr : (p : ℤ) ∣ r := ⟨σ + s, by linarith⟩
        have := Int.le_of_dvd hr0 hdr
        omega
      have h2 : (0 : ℚ) < (((|2 * r - s * (p : ℤ) - a| : ℤ) : ℚ)) / n :=
        div_pos (by exact_mod_cast abs_pos.mpr ha1) hn'
      constructor <;> intro h <;> linarith
    · rw [abs_div_le_iff hn, abs_div_le_iff hn, hmir, ha]
      exact abs_mirror_gen hn hp (hD T hT hT0) σ
  have hmodM : ∀ a : ℤ, a % (p : ℤ) = r % (p : ℤ) →
      (2 * r - s * (p : ℤ) - a) % (p : ℤ) = r % (p : ℤ) := by
    intro a hmod
    obtain ⟨σ, hσ⟩ := Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hmod)
    refine (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (Int.emod_eq_zero_of_dvd ⟨-σ - s, ?_⟩)
    linarith
  have hne0 : ∀ a : ℤ, a % (p : ℤ) = r % (p : ℤ) → a ≠ 0 := by
    intro a hmod h
    rw [h, Int.zero_emod, hrmod] at hmod
    omega
  have hmir_pts : ∀ a ∈ (Conf.ofFamilyRefl F n).cls p r,
      (2 * r - s * (p : ℤ) - a) ∈ (Conf.ofFamilyRefl F n).cls p r := by
    intro a ha
    obtain ⟨hapts, hamod⟩ := Conf.mem_cls.mp ha
    have ha0 := hne0 a hamod
    have hmod' := hmodM a hamod
    have ha1 := hne0 _ hmod'
    refine Conf.mem_cls.mpr ⟨?_, hmod'⟩
    rw [mem_pts_refl_iff F hpos hn ha1]
    rw [mem_pts_refl_iff F hpos hn ha0] at hapts
    exact (support_congr_cells F (fun T hT => hcell a hamod ha0 T hT)).mp hapts
  -- the start window: `k₀ − 1` splits the blocks of `p` as `±r` do, with the type `s`
  obtain ⟨Q, e1, e2, e3, e4⟩ : ∃ Q : ℤ, r + (p : ℤ) * Q ≤ F.k0 n - 1 ∧
      F.k0 n - 1 < r + (p : ℤ) * (Q + 1) ∧ -r + (p : ℤ) * (Q + s) ≤ F.k0 n - 1 ∧
      F.k0 n - 1 < -r + (p : ℤ) * (Q + s + 1) := by
    cases hst0 : F.start with
    | none =>
      have hk : F.k0 n = 0 := by simp [NodeFamily.k0, hst0]
      have hsd1 := hsd 1 (by simp [NodeFamily.datumAt, NodeFamily.startParOf, hst0])
      have hpz : (0 : ℤ) < p := by exact_mod_cast hp
      refine ⟨-1, ?_, ?_, ?_, ?_⟩ <;> rw [hk] <;> push_cast at hsd1 <;> nlinarith
    | some A0 =>
      have hKdef : F.k0 n - 1 = ⌊(n : ℚ) * A0⌋ := by simp [NodeFamily.k0, hst0]
      have hdel := hsd _ (show ((Dm n p r A0 - Dp n p r A0).toNat) ∈
          (F.datumAt n ((p : ℚ) / n) ((r : ℚ) / n)).startPar by
        simp [NodeFamily.datumAt, NodeFamily.startParOf, hst0, Dm, Dp])
      have h3 := Dm_sub_Dp hn hp hr0 hr2 A0
      have hDA : Dm n p r A0 = Dp n p r A0 + s := by omega
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = Dp n p r A0 := ⟨_, rfl⟩
      refine ⟨Q, ?_, ?_, ?_, ?_⟩
      · rw [hKdef]
        exact (Dp_le_iff hn hp Q A0).mp hQ.le
      · rw [hKdef]
        by_contra h
        have := (Dp_le_iff (r := r) hn hp (Q + 1) A0).mpr (not_lt.mp h)
        omega
      · rw [hKdef]
        exact (Dm_le_iff hn hp (Q + s) A0).mp (by omega)
      · rw [hKdef]
        by_contra h
        have := (Dm_le_iff (r := r) hn hp (Q + s + 1) A0).mpr (not_lt.mp h)
        omega
  have hwin : ∀ a ∈ (Conf.ofFamilyRefl F n).cls p r,
      (F.k0 n - 1 - (2 * r - s * (p : ℤ) - a)).toNat / p = (F.k0 n - 1 - -a).toNat / p ∧
      (F.k0 n - 1 - -(2 * r - s * (p : ℤ) - a)).toNat / p = (F.k0 n - 1 - a).toNat / p := by
    intro a ha
    obtain ⟨_, hamod⟩ := Conf.mem_cls.mp ha
    obtain ⟨σ, hσ⟩ := Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hamod)
    have ha' : a = r + (p : ℤ) * σ := by linarith
    subst ha'
    rcases hs with rfl | rfl
    · constructor
      · refine nat_div_eq_of_block hp (Q + σ) _ _ ?_ ?_ ?_ ?_ <;> linarith
      · refine nat_div_eq_of_block hp (Q - σ) _ _ ?_ ?_ ?_ ?_ <;> linarith
    · constructor
      · refine nat_div_eq_of_block hp (Q + σ + 1) _ _ ?_ ?_ ?_ ?_ <;> linarith
      · refine nat_div_eq_of_block hp (Q - σ) _ _ ?_ ?_ ?_ ?_ <;> linarith
  refine ⟨2 * r - s * (p : ℤ), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hsplit⟩
  · intro b hb
    rw [Conf.mem_pts_ofFamilyRefl] at hb ⊢
    simp only [neg_neg, neg_eq_zero]
    tauto
  · intro b
    exact Conf.ofFamilyRefl_ord_neg F n b
  · exact hmir_pts
  · intro a ha
    obtain ⟨_, hamod⟩ := Conf.mem_cls.mp ha
    have ha0 := hne0 a hamod
    have ha1 := hne0 _ (hmodM a hamod)
    rw [Conf.ord_ofFamilyRefl_of_ne F n ha1, Conf.ord_ofFamilyRefl_of_ne F n ha0]
    exact (profile_congr_cells F (fun T hT => (hcell a hamod ha0 T hT).symm))
  · intro a ha
    exact (hwin a ha).1
  · intro a ha
    exact (hwin a ha).2

end

end CatalanCore.Uniform.Content.Generic.UR
