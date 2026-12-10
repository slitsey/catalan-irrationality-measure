module
public import CatalanCore.Uniform.Decay.Machine.Lowner.HelperSites
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class

theorem helperSite_mem (D : ClassDRationalDesign) (r : ℕ) {x : ℝ} (hx : x < 0)
    {n : ℕ} (hn : 0 < n) (hscale : D.stride * r = n) (q : (GroupedResidueLabel D))
    (hq : InteriorLabel D r ((n : ℝ) * x) q) (k : Fin (ep D).nSp) :
    helperSite D x n q ∈ (ep D).sites (resolve D x) n k := by
  let h : Helper D := (groupedResidueHelper D q)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hInt := helper_interior_support D r (mul_neg_of_pos_of_neg hnR hx) q hq.1 hq.2
  rw [hscale] at hInt
  have hScaled : min x (-((D.pole q.1.val).headRate : ℝ)) ≤ (helperCoordinate D ((n : ℝ) * x) q : ℝ) / n ∧
      (helperCoordinate D ((n : ℝ) * x) q : ℝ) / n ≤ max x (-((D.pole q.1.val).headRate : ℝ)) := by
    constructor
    · apply (le_div_iff₀ hnR).mpr
      rw [min_mul_of_nonneg _ _ hnR.le]
      simpa only [mul_comm, min_comm] using hInt.1
    · apply (div_le_iff₀ hnR).mpr
      rw [max_mul_of_nonneg _ _ hnR.le]
      simpa only [mul_comm, max_comm] using hInt.2
  have hrate : (D.pole h.1).headRate = (D.pole q.1.val).headRate :=
    (groupedResidue_same_helper D q).2.1
  have hy : helperCoordinate D ((n : ℝ) * x) q / n ∈ (helperCosetAt D h).sites (resolve D x) n := by
    have hh := coset_mem_sites (helperCosetAt D h) (resolve D x) hn (by norm_num [helperCosetAt])
      (helperInteger D ((n : ℝ) * x) q) ?_
    · simpa [helperCosetAt, helperCoordinate, helperOffset, keptOffset, h, add_comm] using hh
    · refine ⟨(.place (1 + h.1.val), .place (1 + D.poleCount + h.1.val)), by simp [helperCosetAt], ?_⟩
      simp only [helperCosetAt, Endpoint.val, resolve_lo, resolve_hi, Nat.cast_one, one_mul]
      have hpoint : (((helperOffset D h + (helperInteger D ((n : ℝ) * x) q : ℚ)) / n : ℚ) : ℝ) =
          (helperCoordinate D ((n : ℝ) * x) q : ℝ) / n := by
        simp [helperCoordinate, helperOffset, keptOffset, h, add_comm]
      rw [hpoint]
      simpa only [hrate] using hScaled
  let c : Fin ((ep D).species k).cosets.length := ⟨helperSlot D h, helperSlot_lt D k h⟩
  have hget : ((ep D).species k).cosets.get c = helperCosetAt D h := helperCoset_get D k h
  have hy' : helperCoordinate D ((n : ℝ) * x) q / n ∈ (((ep D).species k).cosets.get c).sites (resolve D x) n := by
    rw [hget]
    exact hy
  simpa only [helperSite, c, h] using site_mem_of_coset (ep D) (resolve D x) n k c hy'

theorem helperSite_point (D : ClassDRationalDesign) (x : ℝ) (n : ℕ) (q : (GroupedResidueLabel D)) :
    (helperSite D x n q).1 = helperPoint D ((n : ℝ) * x) q / (n : ℂ) := by
  simp [helperSite, helperPoint]

theorem helperSite_injective (D : ClassDRationalDesign) (x : ℝ) {n : ℕ} (hn : 0 < n) :
    Function.Injective (helperSite D x n) := by
  intro q w he
  have hp := congrArg Prod.fst he
  rw [helperSite_point, helperSite_point] at hp
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hh := (div_left_inj₀ hnC).mp hp
  apply helperCoordinate_injective D ((n : ℝ) * x)
  unfold helperPoint at hh
  exact_mod_cast hh

end CatalanCore.Uniform.Decay.Machine.Lowner

