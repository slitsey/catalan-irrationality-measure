module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerEarlyCorner
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerClassCount

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix CatalanCore.Uniform.Content.Generic CatalanCore.Uniform.Content.Generic.HOL

/-- The design quantities in the L2 count. -/
structure LownerL2Counts where
  firstNullity : ℕ
  earlyRows : ℕ
  earlyCols : ℕ
  poles : ℕ
  sharedEarly : ℕ
  failed : ℕ

def LownerL2Counts.bound (d : LownerL2Counts) (n : ℕ) : ℤ :=
  (d.firstNullity : ℤ) + d.earlyRows + d.earlyCols -
    (min d.earlyRows (min d.earlyCols (d.poles + d.sharedEarly)) : ℕ) - d.failed - (2 * n : ℕ)

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

variable {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hpv : PAdicVal v p)
  (hP : v (algebraMap R K ϖ) = 1)
  (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
  (S : CauchyScheme) (F : CauchyFrame K) (hB : F.BulkRange p)
  (hκ : F.PolarDepth v (algebraMap R K ϖ) 1)

/-- The closed L2 read on the actual normalized matrix and prefix digits. -/
noncomputable def lownerFrameL2Counts : LownerL2Counts := by
  classical
  let k := IsLocalRing.ResidueField R
  let rows := lownerEarlyRows v S F p
  let cols := lownerEarlyCols v S F p
  let D := (lownerEarlyDigit hp hpv hP hR S F hB hκ).submatrix
    (fun i : {i // i ∉ rows} => i.1) (fun j : {j // j ∉ cols} => j.1)
  let V := fun t (ht : t ∈ F.nodes) => lownerResidue hR
    ((algebraMap R K ϖ) ^ 1 * F.f t) (hκ.1 t ht)
  let row := fun i : {i // i ∉ rows} => (F.xs i : ZMod p)
  let col := fun j : {j // j ∉ cols} => (F.ys j : ZMod p)
  let vr := fun i : {i // i ∉ rows} => V (F.xs i) (F.xs_mem_nodes i)
  let vc := fun j : {j // j ∉ cols} => V (F.ys j) (F.ys_mem_nodes j)
  let shared := Finset.univ.filter fun i : ↥rows => ∃ j : ↥cols, (F.xs i : k) = (F.ys j : k)
  exact ⟨F.n - D.rank, rows.card, cols.card,
    lownerClassResidueCount D row col vr vc (lownerRegularPrimeWeight k S p), shared.card,
    (Finset.univ \ lownerGoodClasses D.transpose col vc).card +
    (Finset.univ \ lownerGoodClasses D row vr).card⟩

/-- The closed L2 count bounds the determinant whenever the paper's simple
prefix applies to the actual frame. -/
theorem lownerFrameL2Counts_sound (hϖ : Irreducible ϖ)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hF : ∀ t : ℕ, F.f (t : ℤ) = (RatData.ofTerms S.terms).f t)
    (hnR : ∀ i, 0 ≤ F.xs i) (hnC : ∀ j, 0 ≤ F.ys j)
    (hs : ∀ a ∈ lownerActiveTerms S, a.2 = 1 ∧ ¬ p ∣ a.1.den ∧
      ¬ p ∣ (S.netCoeff a.1 a.2).den)
    (hb : ∑ a ∈ lownerActiveTerms S, S.netCoeff a.1 a.2 = 0) :
    ((lownerFrameL2Counts hp hpv hP hR S F hB hκ).bound F.n : WithTop ℤ) ≤ v F.lowner.det := by
  classical
  let k := IsLocalRing.ResidueField R
  letI : CharP k p := lownerResidueChar hp (lownerPrime_irreducible hp hpv hϖ hP hvR)
  let rows := lownerEarlyRows v S F p
  let cols := lownerEarlyCols v S F p
  let M := lownerEarlyDigit hp hpv hP hR S F hB hκ
  let T := M.submatrix (fun i : ↥rows => i.1) (fun j : ↥cols => j.1)
  let D := M.submatrix (fun i : {i // i ∉ rows} => i.1) (fun j : {j // j ∉ cols} => j.1)
  let V := fun t (ht : t ∈ F.nodes) => lownerResidue hR
    ((algebraMap R K ϖ) ^ 1 * F.f t) (hκ.1 t ht)
  let row := fun i : {i // i ∉ rows} => (F.xs i : ZMod p)
  let col := fun j : {j // j ∉ cols} => (F.ys j : ZMod p)
  let vr := fun i : {i // i ∉ rows} => V (F.xs i) (F.xs_mem_nodes i)
  let vc := fun j : {j // j ∉ cols} => V (F.ys j) (F.ys_mem_nodes j)
  let pos := fun a : ZMod p => (a.val : k)
  let a := lownerRegularPrimeWeight k S p
  let x := fun i : ↥rows => (F.xs i : k)
  let y := fun j : ↥cols => (F.ys j : k)
  have hD (i j) (hij : row i ≠ col j) : D i j = 0 := by
    have hσ : F.xs i % (p : ℤ) ≠ F.ys j % (p : ℤ) := fun he =>
      hij ((ZMod.intCast_eq_intCast_iff' _ _ p).mpr he)
    change lownerEarlyDigit hp hpv hP hR S F hB hκ i.1 j.1 = 0
    rw [lownerEarlyDigit_remaining hp hpv hP hR S F hB hκ hϖ i.1 j.1 i.2 j.2]
    exact lownerFirstDigit_across hpv hP hvR hR F 1 hκ _ _ _ hσ
  have hn (t : ℤ) (ht : 0 ≤ t) (hpole : lownerPolesBelow S p t = ∅) (b : ZMod p) (ha : a b ≠ 0) :
      (t : k) ≠ pos b := by
    have he := lownerRegularPrimeWeight_avoids k S p t.toNat b
      (by simpa only [Int.toNat_of_nonneg ht] using hpole) (fun u hu => (hs u hu).2.1) ha
    have hcast : (t.toNat : k) = (t : k) := by
      rw [← Int.cast_natCast]
      rw [Int.toNat_of_nonneg ht]
    rwa [hcast] at he
  have hx (i : ↥rows) (b : ZMod p) (ha : a b ≠ 0) : x i ≠ pos b :=
    hn _ (hnR i) (Finset.mem_filter.mp i.2).2.1 b ha
  have hy (j : ↥cols) (b : ZMod p) (ha : a b ≠ 0) : y j ≠ pos b :=
    hn _ (hnC j) (Finset.mem_filter.mp j.2).2.1 b ha
  have hT (i : ↥rows) (j : ↥cols) (hne : x i ≠ y j) :
      (y j - x i) * T i j =
        (∑ b : ZMod p, a b * (y j - pos b)⁻¹) - (∑ b : ZMod p, a b * (x i - pos b)⁻¹) := by
    have h := lownerEarlyCorner_displacement hp hpv hϖ hP hvR hR S F hB hκ hF hs hb
      i.1 j.1 i.2 j.2 (hnR i) (hnC j)
      (fun e => hne (congrArg (fun z : ℤ => (z : k)) e))
    simpa only [Int.cast_sub, lownerRegularEval_prime k S p, x, y, a, pos, T, M, Matrix.submatrix_apply]
      using h
  have hr := lownerClassCount_rank T D row col vr vc pos a x y hD hx hy hT
  dsimp only at hr
  have hcross := lownerEarlyClassCross hp hpv hϖ hP hvR hR S F hB hκ
  dsimp only at hcross
  rw [← hcross, Matrix.rank_submatrix] at hr
  have hh := lownerEarlyDigit_rankBound hp hpv hϖ hP hvR hR S F hB hκ _ hr
  have hdim : D.rank ≤ F.n := by
    rw [lownerEarlyRemaining_rank hp hpv hP hR S F hB hκ hϖ hvR]
    exact Matrix.rank_le_width _
  refine le_trans ?_ hh
  apply WithTop.coe_le_coe.mpr
  let w := lownerClassResidueCount D row col vr vc a +
    (Finset.univ.filter fun i : ↥rows => ∃ j : ↥cols, x i = y j).card
  let fR := (Finset.univ \ lownerGoodClasses D.transpose col vc).card
  let fC := (Finset.univ \ lownerGoodClasses D row vr).card
  change ((F.n - D.rank : ℕ) : ℤ) + rows.card + cols.card -
    (min rows.card (min cols.card w) : ℕ) - (fR + fC : ℕ) - (2 * F.n : ℕ) ≤
    (rows.card : ℤ) + cols.card + F.n -
      (min (Fintype.card ↥rows) (min (Fintype.card ↥cols) w) + D.rank + fR + fC : ℕ) -
      (2 * F.n : ℕ)
  rw [Int.ofNat_sub hdim, Fintype.card_coe, Fintype.card_coe]
  push_cast
  omega

end
end CatalanCore.Uniform.Content.Generic.UR
