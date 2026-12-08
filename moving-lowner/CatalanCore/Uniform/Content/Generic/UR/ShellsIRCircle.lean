module

public import CatalanCore.Uniform.Content.Generic.UR.ShellsIRPeriod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! GENERAL-ASTRA §2. The full-circle staircase and its exact degree. -/
namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

private theorem ir_shell_floor_small {p k r : ℤ} (hp : 0 < p)
    (hk : 0 ≤ k) (hkp : k < p) (hr : 0 ≤ r) (hrp : r < p) :
    (k - r) / p = if k < r then -1 else 0 := by
  split_ifs with h
  · have hupper := (Int.ediv_lt_iff_lt_mul hp).mpr (show k - r < 0 * p by omega)
    have hlower := (Int.le_ediv_iff_mul_le hp).mpr (show (-1) * p ≤ k - r by omega)
    omega
  · have hupper := (Int.ediv_lt_iff_lt_mul hp).mpr (show k - r < 1 * p by omega)
    have hlower := (Int.le_ediv_iff_mul_le hp).mpr (show 0 * p ≤ k - r by omega)
    omega

private theorem ir_shell_floor_count (p : ℕ) (r : ℤ) (hr : 0 ≤ r) (hrp : r < p) :
    (∑ k ∈ range p, if (k : ℤ) < r then (1 : ℤ) else 0) = r := by
  rw [← sum_filter]
  have hset : (range p).filter (fun k : ℕ => (k : ℤ) < r) = range r.toNat := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [hset]
  simp [Int.toNat_of_nonneg hr]

theorem ir_shell_floor_at {p k : ℤ} (hp : 0 < p)
    (hk : 0 ≤ k) (hkp : k < p) (c : ℤ) :
    (k - c) / p = -(c / p) - if k < c % p then 1 else 0 := by
  have hc : c % p + (c / p) * p = c := by
    rw [mul_comm]
    exact Int.emod_add_mul_ediv _ _
  have he : k - c = (k - c % p) + (-(c / p)) * p := by
    calc k - c = k - (c % p + (c / p) * p) := by rw [hc]
         _ = _ := by ring
  rw [he, Int.add_mul_ediv_right _ _ hp.ne', ir_shell_floor_small hp hk hkp
    (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)]
  split_ifs <;> omega

/-- One shifted floor summed over a complete residue system. -/
theorem ir_shell_sum_shifted_floor (p : ℕ) (hp : 0 < p) (c : ℤ) :
    (∑ k ∈ range p, ((k : ℤ) - c) / (p : ℤ)) = -c := by
  let q := c / (p : ℤ)
  let r := c % (p : ℤ)
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hr : 0 ≤ r := Int.emod_nonneg _ hp'.ne'
  have hrp : r < p := Int.emod_lt_of_pos _ hp'
  have hc : r + q * (p : ℤ) = c := by
    dsimp [r, q]
    rw [mul_comm]
    exact Int.emod_add_mul_ediv _ _
  calc
    _ = ∑ k ∈ range p, (-q - if (k : ℤ) < r then (1 : ℤ) else 0) := by
      refine sum_congr rfl fun k hk => ?_
      have hkp : (k : ℤ) < p := by exact_mod_cast mem_range.mp hk
      exact ir_shell_floor_at hp' (Int.natCast_nonneg k) hkp c
    _ = -c := by
      rw [sum_sub_distrib, ir_shell_floor_count p r hr hrp]
      simp only [sum_const, card_range, nsmul_eq_mul]
      rw [← hc]
      ring

def irShellStaircase (a b : List ℤ) (p k : ℤ) : ℤ :=
  (b.map (fun x => (k - x) / p)).sum - (a.map (fun x => (k - x) / p)).sum

private theorem ir_shell_list_site_shift (xs : List ℤ) {p : ℤ} (hp : p ≠ 0) (k q : ℤ) :
    (xs.map fun x => (k + q * p - x) / p).sum =
      (xs.map fun x => (k - x) / p).sum + (xs.length : ℤ) * q := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [show k + q * p - x = (k - x) + q * p by ring, Int.add_mul_ediv_right _ _ hp, ih]
    push_cast
    ring

theorem ir_shell_staircase_site_period (a b : List ℤ) {p : ℤ} (hp : p ≠ 0)
    (hlen : a.length = b.length) (k q : ℤ) :
    irShellStaircase a b p (k + q * p) = irShellStaircase a b p k := by
  unfold irShellStaircase
  rw [ir_shell_list_site_shift b hp, ir_shell_list_site_shift a hp, hlen]
  ring

theorem ir_shell_staircase_mod (a b : List ℤ) {p : ℤ} (hp : p ≠ 0)
    (hlen : a.length = b.length) (k : ℤ) :
    irShellStaircase a b p k = irShellStaircase a b p (k % p) := by
  have he := ir_shell_staircase_site_period a b hp hlen (k % p) (k / p)
  rw [mul_comm (k / p), Int.emod_add_mul_ediv] at he
  exact he

private theorem ir_shell_list_floor_sum (p : ℕ) (hp : 0 < p) (a : List ℤ) :
    (∑ k ∈ range p, (a.map (fun x => ((k : ℤ) - x) / (p : ℤ))).sum) = -a.sum := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sum_add_distrib, ir_shell_sum_shifted_floor p hp x, ih]
    ring

/-- The total excess of the staircase above the minimum is d - p m. -/
theorem ir_shell_circle_excess (p : ℕ) (hp : 0 < p) (a b : List ℤ) (m : ℤ) :
    (∑ k ∈ range p, (irShellStaircase a b p k - m)) = a.sum - b.sum - p * m := by
  simp only [irShellStaircase]
  rw [sum_sub_distrib, sum_sub_distrib, ir_shell_list_floor_sum p hp b,
    ir_shell_list_floor_sum p hp a]
  simp only [sum_const, card_range, nsmul_eq_mul]
  ring

/-- At most eight cuts for the four-by-four reader. Coinciding locations
are one cut and net-zero jumps remain cuts. -/
def irShellCircleCuts (a b : List ℤ) (p : ℤ) : Finset ℤ :=
  ((a ++ b).map fun c => c % p).toFinset

theorem ir_shell_circle_cuts_card (a b : List ℤ) (p : ℤ) :
    (irShellCircleCuts a b p).card ≤ a.length + b.length := by
  simpa only [irShellCircleCuts, List.length_map, List.length_append] using
    List.toFinset_card_le ((a ++ b).map fun c => c % p)

private theorem ir_shell_sum_before_wrap {p k z : ℤ} (hp : 0 < p)
    (hk : 0 ≤ k) (hkp : k < p) (hz : 0 ≤ z) (hzp : z < p) (xs : List ℤ)
    (h : ∀ x ∈ xs, k < x % p ∧ x % p ≤ z) :
    (xs.map fun x => (k - x) / p).sum = (xs.map fun x => (z - x) / p).sum - xs.length := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have hx := h x List.mem_cons_self
    have ht := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ht, ir_shell_floor_at hp hk hkp x, ir_shell_floor_at hp hz hzp x,
      if_pos hx.1, if_neg (not_lt_of_ge hx.2)]
    push_cast
    ring

private theorem ir_shell_cut_mem {a b : List ℤ} {p c : ℤ} (hc : c ∈ a ++ b) :
    c % p ∈ irShellCircleCuts a b p :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)

private theorem ir_shell_cut_range {a b : List ℤ} {p z : ℤ} (hp : 0 < p)
    (hz : z ∈ irShellCircleCuts a b p) : 0 ≤ z ∧ z < p := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩

/-- Every integer residue has the value of one of the at most eight cut
positions. Balance deals with the arc through the circle seam. -/
theorem ir_shell_circle_cut_value {p k : ℤ} (hp : 0 < p) (hk : 0 ≤ k) (hkp : k < p)
    (a b : List ℤ) (hlen : a.length = b.length) (hne : (irShellCircleCuts a b p).Nonempty) :
    ∃ z ∈ irShellCircleCuts a b p, irShellStaircase a b p k = irShellStaircase a b p z := by
  let cuts := irShellCircleCuts a b p
  let before := cuts.filter fun z => z ≤ k
  by_cases hb : before.Nonempty
  · let z := before.max' hb
    have hz' : z ∈ before := Finset.max'_mem _ _
    obtain ⟨hz, hzk⟩ := Finset.mem_filter.mp hz'
    obtain ⟨hz0, hzp⟩ := ir_shell_cut_range hp hz
    refine ⟨z, hz, ?_⟩
    have hrow (xs : List ℤ) (hsub : ∀ x ∈ xs, x ∈ a ++ b) :
        (xs.map fun x => (k - x) / p).sum = (xs.map fun x => (z - x) / p).sum := by
      congr 1
      refine List.map_congr_left fun x hx => ?_
      have he : k < x % p ↔ z < x % p := by
        constructor
        · exact hzk.trans_lt
        · intro h
          by_contra! hle
          exact (not_le_of_gt h) (Finset.le_max' before _ (Finset.mem_filter.mpr
            ⟨ir_shell_cut_mem (hsub x hx), hle⟩))
      rw [ir_shell_floor_at hp hk hkp, ir_shell_floor_at hp hz0 hzp]
      simp only [he]
    unfold irShellStaircase
    rw [hrow a (fun _ ha => List.mem_append_left _ ha), hrow b (fun _ hb => List.mem_append_right _ hb)]
  · let z := cuts.max' hne
    have hz : z ∈ cuts := Finset.max'_mem _ _
    obtain ⟨hz0, hzp⟩ := ir_shell_cut_range hp hz
    refine ⟨z, hz, ?_⟩
    have hwrap (c : ℤ) (hc : c ∈ a ++ b) : k < c % p ∧ c % p ≤ z := by
      have hc' : c % p ∈ cuts := ir_shell_cut_mem hc
      refine ⟨?_, Finset.le_max' cuts _ hc'⟩
      by_contra! hle
      exact hb ⟨c % p, Finset.mem_filter.mpr ⟨hc', hle⟩⟩
    unfold irShellStaircase
    rw [ir_shell_sum_before_wrap hp hk hkp hz0 hzp b (fun x hx => hwrap x (List.mem_append_right _ hx)),
      ir_shell_sum_before_wrap hp hk hkp hz0 hzp a (fun x hx => hwrap x (List.mem_append_left _ hx)), hlen]
    ring

def irShellCircleMin (a b : List ℤ) (p : ℤ) : WithTop ℤ :=
  ((irShellCircleCuts a b p).image (irShellStaircase a b p)).min

theorem ir_shell_circle_min_le {p k m : ℤ} (hp : 0 < p) (hk : 0 ≤ k) (hkp : k < p)
    (a b : List ℤ) (hlen : a.length = b.length) (hne : (irShellCircleCuts a b p).Nonempty)
    (hm : irShellCircleMin a b p = (m : WithTop ℤ)) :
    m ≤ irShellStaircase a b p k := by
  obtain ⟨z, hz, he⟩ := ir_shell_circle_cut_value hp hk hkp a b hlen hne
  have hv : irShellStaircase a b p z ∈ (irShellCircleCuts a b p).image (irShellStaircase a b p) :=
    Finset.mem_image.mpr ⟨z, hz, rfl⟩
  have h := Finset.min_le hv
  change irShellCircleMin a b p ≤ _ at h
  rw [hm] at h
  rw [he]
  exact WithTop.coe_le_coe.mp h

theorem ir_shell_circle_min_le_site {p k m : ℤ} (hp : 0 < p) (a b : List ℤ)
    (hlen : a.length = b.length) (hne : (irShellCircleCuts a b p).Nonempty)
    (hm : irShellCircleMin a b p = (m : WithTop ℤ)) :
    m ≤ irShellStaircase a b p k := by
  rw [ir_shell_staircase_mod a b hp.ne' hlen k]
  exact ir_shell_circle_min_le hp (Int.emod_nonneg k hp.ne') (Int.emod_lt_of_pos k hp) a b hlen hne hm

def irShellCircleRead (a b : List ℤ) (p Q : ℤ) : Option ℤ := do
  let cuts := irShellCircleCuts a b p
  let f := irShellStaircase a b p
  let m ← WithTop.recTopCoe none some (irShellCircleMin a b p)
  let U := (cuts.filter fun k => f k = m).card = 1
  let δ := a.sum - b.sum - p * m
  return Q + m - 1 + if U ∧ δ ≤ p - 2 then 1 else 0

end CatalanCore.Uniform.Content.Generic.UR
