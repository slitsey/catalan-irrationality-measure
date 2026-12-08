module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaTailImbalance
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaFibreRank
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerFibre

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix CatalanCore.Uniform.Content.Generic.HOL

/-- Align the residue labels with the start of the consecutive extra run. -/
def lownerLambdaExtraResidue (r p : ℕ) (t : ℤ) : ℕ :=
  ((t - (r : ℤ)) % (p : ℤ)).toNat

theorem lownerLambdaExtraResidue_add (r p t : ℕ) :
    lownerLambdaExtraResidue r p ((r : ℤ) + (t : ℤ)) = t % p := by
  unfold lownerLambdaExtraResidue
  rw [add_sub_cancel_left, ← Int.natCast_mod, Int.toNat_natCast]

private theorem lownerLambda_frame_single_fibre (r m p s b : ℕ) (I : List ℕ) (hb : b < 2) :
    let C := (coreSet r I).filter fun t => lownerLambdaExtraResidue r p t = s
    let E := (Finset.range m).image fun i : ℕ => (r : ℤ) + 2 * i + b
    (((coreSet r I) ∪ E).filter fun t => lownerLambdaExtraResidue r p t = s).card =
      C.card + (lownerLambdaExtraFibre (2 * m) p s b).card := by
  dsimp only
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  · congr 1
    let f := fun t : ℕ => (r : ℤ) + (t : ℤ)
    have heq : (((Finset.range m).image fun i : ℕ => (r : ℤ) + 2 * i + b).filter
        fun t => lownerLambdaExtraResidue r p t = s) =
        (lownerLambdaExtraFibre (2 * m) p s b).image f := by
      ext t
      constructor
      · intro ht
        obtain ⟨hi₀, hi₁⟩ := Finset.mem_filter.mp ht
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi₀
        have e : (r : ℤ) + 2 * i + b = f (2 * i + b) := by dsimp [f]; push_cast; ring
        rw [e] at hi₁ ⊢
        rw [lownerLambdaExtraResidue_add] at hi₁
        have hlt := Finset.mem_range.mp hi
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hi₁, by omega⟩)
      · intro ht
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hu₀, hu₁, hu₂⟩ := Finset.mem_filter.mp hu
        have hlt := Finset.mem_range.mp hu₀
        refine Finset.mem_filter.mpr ⟨?_, show lownerLambdaExtraResidue r p (f u) = s from
          (lownerLambdaExtraResidue_add r p u).trans hu₁⟩
        refine Finset.mem_image.mpr ⟨u / 2, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only [f]
        have h : 2 * (u / 2) + b = u := by omega
        exact_mod_cast (show r + 2 * (u / 2) + b = r + u by omega)
    rw [heq, Finset.card_image_of_injective]
    intro i j h
    dsimp only [f] at h
    omega
  · rw [Finset.disjoint_left]
    intro t ht hu
    have h := coreSet_lt (Finset.mem_filter.mp ht).1
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
    omega

/-- The fixed deletions affect both sides equally in each residue class. -/
theorem lownerLambda_frame_fibre_gap (r m p s : ℕ) (I : List ℕ) :
    ((colSet r m I).filter (fun t => lownerLambdaExtraResidue r p t = s)).card -
      ((rowSet r m I).filter (fun t => lownerLambdaExtraResidue r p t = s)).card =
        (lownerLambdaExtraFibre (2 * m) p s 1).card -
          (lownerLambdaExtraFibre (2 * m) p s 0).card := by
  have hc := lownerLambda_frame_single_fibre r m p s 1 I (by decide)
  have hr := lownerLambda_frame_single_fibre r m p s 0 I (by decide)
  simp only [Nat.cast_one, Nat.cast_zero, add_zero] at hc hr
  rw [colSet, rowSet, hc, hr, Nat.add_sub_add_left]

theorem lownerLambdaExtraResidue_lt {r p : ℕ} (hp : 0 < p) (t : ℤ) :
    lownerLambdaExtraResidue r p t < p := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hl := Int.emod_lt_of_pos (t - (r : ℤ)) hp'
  have h0 := Int.emod_nonneg (t - (r : ℤ)) hp'.ne'
  rw [← Int.toNat_of_nonneg h0] at hl
  exact_mod_cast hl

theorem lownerLambdaExtraResidue_eq_of_emod_eq (r p : ℕ) {t u : ℤ}
    (he : t % (p : ℤ) = u % (p : ℤ)) :
    lownerLambdaExtraResidue r p t = lownerLambdaExtraResidue r p u := by
  unfold lownerLambdaExtraResidue
  rw [Int.sub_emod, Int.sub_emod (a := u), he]

private theorem lownerLambda_index_fibre_card {n : ℕ} (g : Fin n → ℤ) (hg : Function.Injective g)
    (r p s : ℕ) :
    ((Finset.univ.filter fun i => lownerLambdaExtraResidue r p (g i) = s)).card =
      (((Finset.univ.image g).filter fun t => lownerLambdaExtraResidue r p t = s)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ hg]

/-- Evaluating the tail nullity from the actual index sets of the
compiled matrix. The core is shared and contributes no imbalance. -/
theorem lownerLambda_tail_corank {K k : Type*} [Field K] [Field k] (D : RatData K) (x : K)
    (r m : ℕ) (I : List ℕ) {p : ℕ} (hp : 0 < p) (hp₂ : p % 2 = 1)
    (A : Matrix (Fin (frameOfCell D x r m I).n) (Fin (frameOfCell D x r m I).n) k)
    (hA : ∀ i j, (frameOfCell D x r m I).xs i % (p : ℤ) ≠
        (frameOfCell D x r m I).ys j % (p : ℤ) → A i j = 0) :
    min (m % p) (p - m % p) ≤ (frameOfCell D x r m I).n - A.rank := by
  let F := frameOfCell D x r m I
  let row (i : Fin F.n) : Fin p :=
    ⟨lownerLambdaExtraResidue r p (F.xs i), lownerLambdaExtraResidue_lt hp _⟩
  let col (j : Fin F.n) : Fin p :=
    ⟨lownerLambdaExtraResidue r p (F.ys j), lownerLambdaExtraResidue_lt hp _⟩
  have hsep (i j : Fin F.n) (h : row i ≠ col j) : A i j = 0 := by
    apply hA
    intro he
    apply h
    exact Fin.ext (lownerLambdaExtraResidue_eq_of_emod_eq r p he)
  have hgap (s : Fin p) :
      (Finset.univ.filter (fun j => col j = s)).card -
        (Finset.univ.filter (fun i => row i = s)).card =
          (lownerLambdaExtraFibre (2 * m) p s.val 1).card -
          (lownerLambdaExtraFibre (2 * m) p s.val 0).card := by
    simp only [row, col, Fin.ext_iff]
    rw [lownerLambda_index_fibre_card F.ys F.hys, lownerLambda_index_fibre_card F.xs F.hxs]
    change (F.C.filter _).card - (F.R.filter _).card = _
    rw [frameOfCell_C, frameOfCell_R]
    exact lownerLambda_frame_fibre_gap r m p s.val I
  rw [← lownerLambda_extra_imbalance m p hp hp₂,
    ← Fin.sum_univ_eq_sum_range (fun s => (lownerLambdaExtraFibre (2 * m) p s 1).card -
      (lownerLambdaExtraFibre (2 * m) p s 0).card)]
  refine le_trans ?_ (lownerLambda_fibre_corank_ge A row col hsep)
  exact (Finset.sum_congr rfl fun s _ => (hgap s).symm).le

end CatalanCore.Uniform.Content.Generic.UR
