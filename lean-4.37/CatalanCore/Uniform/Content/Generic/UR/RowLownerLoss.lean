module

public import CatalanCore.Uniform.Content.Generic.HOL.FrameBridge

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

section

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

/-- Denominator loss of one value, including the zero value. -/
def lownerDenLoss (x : K) : ℕ := (-(v x).untopD 0).toNat

theorem lownerDenLoss_bound (x : K) : ((-(lownerDenLoss v x : ℤ) : ℤ) : WithTop ℤ) ≤ v x := by
  by_cases ht : v x = ⊤
  · rw [ht]
    exact le_top
  · obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp ht
    simp only [lownerDenLoss, ← hz, WithTop.untopD_coe, WithTop.coe_le_coe]
    omega

/-- Loss for a finite frame, using the actual prefix, diagonal and node divisor
valuations. The diagonal is read only at common nodes. -/
def lownerEntryLoss (F : CauchyFrame K) : ℕ :=
  let prefixLoss := F.nodes.sup fun t => lownerDenLoss v (F.f t)
  let divisor := (F.nodes ×ˢ F.nodes).sup fun ts : ℤ × ℤ =>
    lownerDenLoss v (((ts.2 - ts.1 : ℤ) : K)⁻¹)
  let diagonal := (F.R ∩ F.C).sup fun t => lownerDenLoss v (F.d t)
  max diagonal (prefixLoss + divisor)

theorem lownerEntryLoss_bound (F : CauchyFrame K) (i j : Fin F.n) :
    ((-(lownerEntryLoss v F : ℤ) : ℤ) : WithTop ℤ) ≤ v (F.lowner i j) := by
  let L := lownerEntryLoss v F
  let Lf : ℕ := F.nodes.sup fun z => lownerDenLoss v (F.f z)
  let Li : ℕ := (F.nodes ×ˢ F.nodes).sup fun ts : ℤ × ℤ =>
    lownerDenLoss v (((ts.2 - ts.1 : ℤ) : K)⁻¹)
  have hx := F.xs_mem_nodes i
  have hy := F.ys_mem_nodes j
  have hn (t : ℤ) (ht : t ∈ F.nodes) :
      ((-(Lf : ℤ) : ℤ) : WithTop ℤ) ≤ v (F.f t) := by
    have hle : lownerDenLoss v (F.f t) ≤ Lf :=
      Finset.le_sup (f := fun z => lownerDenLoss v (F.f z)) ht
    have hle' : (lownerDenLoss v (F.f t) : ℤ) ≤ (Lf : ℤ) := by exact_mod_cast hle
    exact (WithTop.coe_le_coe.2 (neg_le_neg hle')).trans (lownerDenLoss_bound v _)
  by_cases he : F.xs i = F.ys j
  · rw [F.lowner_apply_diag i j he]
    have hmem : F.xs i ∈ F.R ∩ F.C := by
      simp only [Finset.mem_inter, CauchyFrame.R, CauchyFrame.C, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨i, rfl⟩, ⟨j, he.symm⟩⟩
    have hd : lownerDenLoss v (F.d (F.xs i)) ≤ L := by
      exact (Finset.le_sup (f := fun t => lownerDenLoss v (F.d t)) hmem).trans (le_max_left _ _)
    have hd' : (lownerDenLoss v (F.d (F.xs i)) : ℤ) ≤ (L : ℤ) := by exact_mod_cast hd
    exact (WithTop.coe_le_coe.2 (neg_le_neg hd')).trans (lownerDenLoss_bound v _)
  · rw [F.lowner_apply_ne i j he, AddValuation.map_mul]
    have hdiv : lownerDenLoss v (((F.ys j - F.xs i : ℤ) : K)⁻¹) ≤ Li :=
      Finset.le_sup (b := (F.xs i, F.ys j))
        (f := fun ts : ℤ × ℤ => lownerDenLoss v (((ts.2 - ts.1 : ℤ) : K)⁻¹))
        (Finset.mem_product.mpr ⟨hx, hy⟩)
    have hentry := add_le_add (lownerDenLoss_bound v (((F.ys j - F.xs i : ℤ) : K)⁻¹))
      (AddValuation.map_le_sub (v := v) (hn _ hy) (hn _ hx))
    refine le_trans ?_ hentry
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    have htotal : Lf + Li ≤ L := le_max_right _ _
    have sum_le : lownerDenLoss v (((F.ys j - F.xs i : ℤ) : K)⁻¹) + Lf ≤ L := by
      rw [add_comm]
      exact (Nat.add_le_add_left hdiv _).trans htotal
    have sum_le' : (lownerDenLoss v (((F.ys j - F.xs i : ℤ) : K)⁻¹) : ℤ) +
        (Lf : ℤ) ≤ (L : ℤ) := by exact_mod_cast sum_le
    change -(L : ℤ) ≤ _
    omega

/-- A uniform loss bound for all entries yields the corresponding constant
rung bound on every minor. -/
theorem lownerEntryLoss_minor {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (F : CauchyFrame K) {h : ℕ} (i j : Fin h → Fin F.n) :
    ((-((h * lownerEntryLoss v F : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      v (F.lowner.submatrix i j).det := by
  have hp1 : v (p : K) = 1 := by
    rw [hpv.nat p hp.pos, Nat.multiplicity_self hp.one_lt]
    rfl
  let L := lownerEntryLoss v F
  let H := F.lowner.submatrix i j
  have hpow (k : ℕ) : v ((p : K) ^ k) = ((k : ℕ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, hp1]
    simp
  have hint : ∀ a b, 0 ≤ v ((((p : K) ^ L) • H) a b) := by
    intro a b
    change 0 ≤ v ((p : K) ^ L * F.lowner (i a) (j b))
    rw [AddValuation.map_mul, hpow]
    have hb := add_le_add (le_refl ((L : ℕ) : WithTop ℤ))
      (lownerEntryLoss_bound v F (i a) (j b))
    simpa [L, ← WithTop.coe_add] using hb
  have hd := v_det_nonneg (v := v) _ hint
  rw [Matrix.det_smul, Fintype.card_fin, AddValuation.map_mul, ← pow_mul, hpow] at hd
  change ((-((h * L : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ v H.det
  rw [Nat.mul_comm]
  exact neg_le_of_nonneg_add hd

end
end CatalanCore.Uniform.Content.Generic.UR
