module

public import CatalanCore.Uniform.Content.Generic.UR.RowL3ReflConf

@[expose] public section

/-!
# Row L3 on the reflected spine: the two mirror windows are one set of lattice points

For the pole `a` of the x-class `ρ` (`p ∤ 2a`) and the start `k₀ = K₀ + 1` with `|a| ≤ K₀` (the poles lie left
of the start), the window points of `a` (`a < ξ ≤ K₀`, `ξ ≡ a`) and of the mirror pole `−a` (`−a < ξ ≤ K₀`,
`ξ ≡ −a`) are carried by `ξ ↦ |ξ|` bijectively onto the positive lattice points `1 ≤ j ≤ K₀`,
`j ≡ ±a`, `j ≠ |a|`.  So the window cap of the reflected class is a sum over a set that does not depend on the
sign of the pole, and is read from the class nodes `y = j/n ∈ (0, A₀]`, `y ≠ y₀`.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

/-- The positive lattice points `1 ≤ j ≤ K₀` with `j ≡ ±a (mod p)`, other than `|a|`. -/
def reflNodes (p : ℕ) (a K0 : ℤ) : Finset ℤ :=
  (Finset.Icc 1 K0).filter fun j => ((p : ℤ) ∣ j - a ∨ (p : ℤ) ∣ j + a) ∧ j ≠ |a|

lemma mem_reflNodes {p : ℕ} {a K0 j : ℤ} :
    j ∈ reflNodes p a K0 ↔ (1 ≤ j ∧ j ≤ K0) ∧ ((p : ℤ) ∣ j - a ∨ (p : ℤ) ∣ j + a) ∧ j ≠ |a| := by
  simp [reflNodes]

/-- The window points `ξ = a + i`, `p ∣ i`, `1 ≤ i ≤ (K₀ − a)₊`, as integers. -/
def winInts (p : ℕ) (a K0 : ℤ) : Finset ℤ := (winPts p (K0 - a).toNat).image fun i : ℕ => a + (i : ℤ)

lemma mem_winInts {p : ℕ} {a K0 ξ : ℤ} :
    ξ ∈ winInts p a K0 ↔ a < ξ ∧ ξ ≤ K0 ∧ (p : ℤ) ∣ ξ - a := by
  unfold winInts winPts
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨i, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    refine ⟨by omega, by omega, ?_⟩
    have : a + (i : ℤ) - a = (i : ℤ) := by ring
    rw [this]; exact Int.natCast_dvd_natCast.mpr h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(ξ - a).toNat, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    have hnn : (((ξ - a).toNat : ℕ) : ℤ) = ξ - a := Int.toNat_of_nonneg (by omega)
    exact Int.natCast_dvd_natCast.mp (by rw [hnn]; exact h3)

lemma winInts_inj (a : ℤ) : Function.Injective fun i : ℕ => a + (i : ℤ) := fun i i' h => by
  simp only at h; omega

/-- **The mirror windows are one set**: for any weight `G` of lattice points. -/
theorem sum_mirror_windows (p : ℕ) (a K0 : ℤ) (hna : ¬ (p : ℤ) ∣ 2 * a) (hK : |a| ≤ K0) (G : ℤ → ℕ) :
    ∑ i ∈ winPts p (K0 - a).toNat, G |a + (i : ℤ)| +
      ∑ i ∈ winPts p (K0 - -a).toNat, G |(-a) + (i : ℤ)| = ∑ j ∈ reflNodes p a K0, G j := by
  classical
  have hna1 : ¬ (p : ℤ) ∣ a := fun h => hna (dvd_mul_of_dvd_right h 2)
  have hpos : 1 ≤ |a| := by
    rcases eq_or_ne a 0 with h | h
    · exact absurd (h ▸ dvd_zero _) hna1
    · exact Int.one_le_abs h
  have e1 : ∑ i ∈ winPts p (K0 - a).toNat, G |a + (i : ℤ)| = ∑ ξ ∈ winInts p a K0, G |ξ| := by
    unfold winInts
    rw [Finset.sum_image (fun i _ i' _ h => winInts_inj a h)]
  have e2 : ∑ i ∈ winPts p (K0 - -a).toNat, G |(-a) + (i : ℤ)| = ∑ ξ ∈ winInts p (-a) K0, G |ξ| := by
    unfold winInts
    rw [Finset.sum_image (fun i _ i' _ h => winInts_inj (-a) h)]
  rw [e1, e2]
  have hdisj : Disjoint (winInts p a K0) (winInts p (-a) K0) := by
    rw [Finset.disjoint_left]
    intro ξ h1 h2
    obtain ⟨-, -, d1⟩ := mem_winInts.mp h1
    obtain ⟨-, -, d2⟩ := mem_winInts.mp h2
    apply hna
    have := dvd_sub d1 d2
    have e : ξ - a - (ξ - -a) = -(2 * a) := by ring
    rw [e, dvd_neg] at this
    exact this
  rw [← Finset.sum_union hdisj]
  have hinj : Set.InjOn (fun ξ : ℤ => |ξ|) ↑(winInts p a K0 ∪ winInts p (-a) K0) := by
    intro ξ hξ ξ' hξ' hab
    have hab' : |ξ| = |ξ'| := hab
    rcases abs_eq_abs.mp hab' with h | h
    · exact h
    · exfalso
      have h' : ξ' = -ξ := by omega
      subst h'
      have hξ1 := Finset.mem_union.mp hξ
      have hξ2 := Finset.mem_union.mp hξ'
      rcases hξ1 with h1 | h1 <;> rcases hξ2 with h2 | h2
      · obtain ⟨l1, -, d1⟩ := mem_winInts.mp h1
        obtain ⟨l2, -, d2⟩ := mem_winInts.mp h2
        apply hna
        have := dvd_add d1 d2
        have e : ξ - a + (-ξ - a) = -(2 * a) := by ring
        rw [e, dvd_neg] at this
        exact this
      · obtain ⟨l1, -, -⟩ := mem_winInts.mp h1
        obtain ⟨l2, -, -⟩ := mem_winInts.mp h2
        omega
      · obtain ⟨l1, -, -⟩ := mem_winInts.mp h1
        obtain ⟨l2, -, -⟩ := mem_winInts.mp h2
        omega
      · obtain ⟨l1, -, d1⟩ := mem_winInts.mp h1
        obtain ⟨l2, -, d2⟩ := mem_winInts.mp h2
        apply hna
        have := dvd_add d1 d2
        have e : ξ - -a + (-ξ - -a) = 2 * a := by ring
        rw [e] at this
        exact this
  rw [← Finset.sum_image (f := G) (g := fun ξ : ℤ => |ξ|) (fun x hx y hy hxy => hinj hx hy hxy)]
  congr 1
  ext j
  rw [Finset.mem_image, mem_reflNodes]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    rcases Finset.mem_union.mp hξ with h1 | h1
    · obtain ⟨l1, u1, d1⟩ := mem_winInts.mp h1
      have hξ0 : ξ ≠ 0 := by
        rintro rfl
        apply hna1
        have : (p : ℤ) ∣ -a := by simpa using d1
        exact (dvd_neg.mp this)
      refine ⟨⟨Int.one_le_abs hξ0, ?_⟩, ?_, ?_⟩
      · rcases abs_cases ξ with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases a with ⟨e', _⟩ | ⟨e', _⟩ <;> omega
      · rcases abs_cases ξ with ⟨e, _⟩ | ⟨e, _⟩
        · left; rw [e]; exact d1
        · right
          rw [e]
          have : (p : ℤ) ∣ -(ξ - a) := (dvd_neg).mpr d1
          have e2 : -(ξ - a) = -ξ + a := by ring
          rwa [e2] at this
      · intro heq
        rcases abs_cases ξ with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases a with ⟨e', _⟩ | ⟨e', _⟩
        · omega
        · apply hna
          have : ξ = -a := by omega
          rw [this] at d1
          have e3 : -a - a = -(2 * a) := by ring
          rw [e3, dvd_neg] at d1
          exact d1
        · omega
        · omega
    · obtain ⟨l1, u1, d1⟩ := mem_winInts.mp h1
      have hξ0 : ξ ≠ 0 := by
        rintro rfl
        apply hna1
        have : (p : ℤ) ∣ a := by simpa using d1
        exact this
      refine ⟨⟨Int.one_le_abs hξ0, ?_⟩, ?_, ?_⟩
      · rcases abs_cases ξ with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases a with ⟨e', _⟩ | ⟨e', _⟩ <;> omega
      · rcases abs_cases ξ with ⟨e, _⟩ | ⟨e, _⟩
        · right; rw [e]
          have : ξ + a = ξ - -a := by ring
          rw [this]; exact d1
        · left
          rw [e]
          have : (p : ℤ) ∣ -(ξ - -a) := (dvd_neg).mpr d1
          have e2 : -(ξ - -a) = -ξ - a := by ring
          rwa [e2] at this
      · intro heq
        rcases abs_cases ξ with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases a with ⟨e', _⟩ | ⟨e', _⟩
        · apply hna
          have : ξ = a := by omega
          rw [this] at d1
          have e3 : a - -a = 2 * a := by ring
          rwa [e3] at d1
        · omega
        · omega
        · omega
  · rintro ⟨⟨h1, h2⟩, hd, hne⟩
    rcases hd with hd | hd
    · -- j ≡ a
      by_cases hlt : a < j
      · refine ⟨j, Finset.mem_union_left _ (mem_winInts.mpr ⟨hlt, h2, hd⟩), abs_of_pos (by omega)⟩
      · have hlt' : j < a := by
          rcases lt_or_eq_of_le (not_lt.mp hlt) with h | h
          · exact h
          · exfalso; apply hne; rw [h]; rcases abs_cases a with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
        refine ⟨-j, Finset.mem_union_right _ (mem_winInts.mpr ⟨by omega, ?_, ?_⟩), ?_⟩
        · rcases abs_cases a with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
        · have : (p : ℤ) ∣ -(j - a) := (dvd_neg).mpr hd
          have e2 : -(j - a) = -j - -a := by ring
          rwa [e2] at this
        · rw [abs_neg]; exact abs_of_pos (by omega)
    · -- j ≡ -a
      by_cases hlt : -a < j
      · refine ⟨j, Finset.mem_union_right _ (mem_winInts.mpr ⟨hlt, h2, ?_⟩), abs_of_pos (by omega)⟩
        have : j - -a = j + a := by ring
        rw [this]; exact hd
      · have hlt' : j < -a := by
          rcases lt_or_eq_of_le (not_lt.mp hlt) with h | h
          · exact h
          · exfalso; apply hne; rw [h]; rcases abs_cases a with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
        refine ⟨-j, Finset.mem_union_left _ (mem_winInts.mpr ⟨by omega, ?_, ?_⟩), ?_⟩
        · rcases abs_cases a with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
        · have : (p : ℤ) ∣ -(j + a) := (dvd_neg).mpr hd
          have e2 : -(j + a) = -j - a := by ring
          rwa [e2] at this
        · rw [abs_neg]; exact abs_of_pos (by omega)

lemma winPts_mono (p : ℕ) {N N' : ℕ} (h : N ≤ N') : winPts p N ⊆ winPts p N' := by
  intro i hi
  simp only [winPts, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
  exact ⟨⟨hi.1.1, by omega⟩, hi.2⟩

/-- **The mirror windows are bounded by the lattice nodes up to `max (K₀, |a|)`**: no condition that the pole
lies left of the start. -/
theorem sum_mirror_windows_le (p : ℕ) (a K0 : ℤ) (hna : ¬ (p : ℤ) ∣ 2 * a) (G : ℤ → ℕ) :
    ∑ i ∈ winPts p (K0 - a).toNat, G |a + (i : ℤ)| +
      ∑ i ∈ winPts p (K0 - -a).toNat, G |(-a) + (i : ℤ)| ≤
        ∑ j ∈ reflNodes p a (max K0 |a|), G j := by
  rw [← sum_mirror_windows p a (max K0 |a|) hna (le_max_right _ _) G]
  refine add_le_add (Finset.sum_le_sum_of_subset (winPts_mono p ?_)) (Finset.sum_le_sum_of_subset (winPts_mono p ?_))
  · have := le_max_left K0 |a|; omega
  · have := le_max_left K0 |a|; omega

end CatalanCore.Uniform.Content.Generic.UR
