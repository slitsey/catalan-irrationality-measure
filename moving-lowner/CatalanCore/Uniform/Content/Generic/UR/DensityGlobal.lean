module

public import CatalanCore.Uniform.Content.Generic.UR.DensityLen
public import CatalanCore.Uniform.Content.Generic.UR.DensityList
public import CatalanCore.Uniform.Content.Generic.UR.DensityLip

@[expose] public section

/-! The continuum rung counts and the bounded-search ladder, evaluated at the actual floor vector. -/

set_option autoImplicit false

open Finset Set

namespace CatalanCore.Uniform.Content.Generic.UR

/-- The continuum number of rungs at or below `w` from the ordinary classes. -/
noncomputable def keyDensityCount (F : NodeFamily) (q : QVec F.rowFam) (h : ℕ)
    (x : ℝ) (w : ℤ) : ℝ :=
  ∑ s : TyBits F.rowFam, (spec F.rowFam q s).lenR x * rcnt (LstOf F q s h) w

/-- Bounded-search density for a count model, read at the actual floor vector. -/
noncomputable def keyLadderFrom (G : NodeFamily) (H : ℚ)
    (lo hi : QVec G → ℤ) (N : QVec G → ℝ → ℤ → ℝ) (x : ℝ) : ℝ := by
  classical
  let q := qvecR G x
  let cuts := Finset.Icc (lo q) (hi q)
  exact if hn : cuts.Nonempty then
    cuts.sup' hn (LF (N q x) H (lo q))
  else 0

/-- Bounded-search density with the test size frozen by the floor vector. -/
noncomputable def keyLadderDensity (F : NodeFamily) (H : ℚ)
    (lo hi : QVec F.rowFam → ℤ) (size : QVec F.rowFam → ℕ) (x : ℝ) : ℝ :=
  keyLadderFrom F.rowFam H lo hi (fun q => keyDensityCount F q (size q)) x

/-- On a structural cell the continuum count has rational affine coefficients. -/
theorem keyDensityCount_affine (F : NodeFamily) (q : QVec F.rowFam) (h : ℕ)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r)
    (hfree : ∀ b ∈ F.rowFam.breaks, (b : ℝ) ∉ Ioo l r) :
    ∃ A B : ℤ → ℚ, ∀ w : ℤ, ∀ x ∈ Ioo l r,
      keyDensityCount F q h x w = (A w : ℝ) + (B w : ℝ) * x := by
  classical
  have hlen (s : TyBits F.rowFam) := lenR_affine q s hl hlr hfree
  choose A B hab using hlen
  refine ⟨fun w => ∑ s, A s * rcnt (LstOf F q s h) w,
    fun w => ∑ s, B s * rcnt (LstOf F q s h) w, ?_⟩
  intro w x hx
  unfold keyDensityCount
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by rw [hab s x hx]; ring

/-- A piecewise affine count model gives a finite maximum representation of its
ladder with an affine normalisation. -/
theorem keyLadderFrom_local (G : NodeFamily) (H : ℚ) (lo hi : QVec G → ℤ)
    (N : QVec G → ℝ → ℤ → ℝ) {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r)
    (hfree : ∀ b ∈ G.breaks, (b : ℝ) ∉ Ioo l r) (hcut : ∀ q, lo q ≤ hi q)
    (hN : ∀ q, ∃ A B : ℤ → ℚ, ∀ w x, x ∈ Ioo l r → N q x w = (A w : ℝ) + (B w : ℝ) * x)
    (A₀ B₀ : ℚ) :
    ∃ fam : Finset (ℚ × ℚ), ∃ hn : fam.Nonempty, ∀ x ∈ Ioo l r,
      keyLadderFrom G H lo hi N x + ((A₀ : ℝ) + (B₀ : ℝ) * x) =
        (PMModel.mk l r fam hn).ev x := by
  classical
  let x₀ := (l + r) / 2
  have hx₀ : x₀ ∈ Ioo l r := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  let q := qvecR G x₀
  obtain ⟨A, B, hAB⟩ := hN q
  let pair (c : ℤ) : ℚ × ℚ :=
    (H * c - (∑ w ∈ Finset.Ico (lo q) c, A w) + A₀,
      -(∑ w ∈ Finset.Ico (lo q) c, B w) + B₀)
  let cuts := Finset.Icc (lo q) (hi q)
  have hne : cuts.Nonempty := ⟨lo q, Finset.mem_Icc.mpr ⟨le_rfl, hcut q⟩⟩
  refine ⟨cuts.image pair, hne.image _, fun x hx => ?_⟩
  have hq : qvecR G x = q := qvecR_eq_of_free hl hfree hx hx₀
  have hval (c : ℤ) : ((pair c).1 : ℝ) + ((pair c).2 : ℝ) * x =
      LF (N q x) H (lo q) c + ((A₀ : ℝ) + (B₀ : ℝ) * x) := by
    have hABx (w : ℤ) : N q x w = (A w : ℝ) + (B w : ℝ) * x := hAB w x hx
    unfold pair LF Lsum
    simp only [hABx, Finset.sum_add_distrib, ← Finset.sum_mul]
    push_cast
    ring
  unfold keyLadderFrom
  have hn' : (Finset.Icc (lo q) (hi q)).Nonempty := hne
  simp only [hq, dite_eq_left hn', PMModel.ev, Finset.sup'_image, Function.comp_apply]
  change cuts.sup' hne (LF (N q x) H (lo q)) +
      ((A₀ : ℝ) + (B₀ : ℝ) * x) = cuts.sup' hne (fun c =>
        ((pair c).1 : ℝ) + ((pair c).2 : ℝ) * x)
  apply le_antisymm
  · obtain ⟨c, hc, he⟩ := Finset.exists_mem_eq_sup' hne (LF (N q x) H (lo q))
    rw [he, ← hval]
    exact Finset.le_sup' (fun c : ℤ => ((pair c).1 : ℝ) + ((pair c).2 : ℝ) * x) hc
  · refine sup'_le _ _ fun c hc => ?_
    rw [hval]
    exact add_le_add (Finset.le_sup' (LF (N q x) H (lo q)) hc) le_rfl

/-- The ordinary class density with an affine normaliser on a structural cell. -/
theorem keyLadderDensity_local (F : NodeFamily) (H : ℚ) (lo hi : QVec F.rowFam → ℤ)
    (size : QVec F.rowFam → ℕ) {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r)
    (hfree : ∀ b ∈ F.rowFam.breaks, (b : ℝ) ∉ Ioo l r) (hcut : ∀ q, lo q ≤ hi q)
    (A₀ B₀ : ℚ) :
    ∃ fam : Finset (ℚ × ℚ), ∃ hn : fam.Nonempty, ∀ x ∈ Ioo l r,
      keyLadderDensity F H lo hi size x + ((A₀ : ℝ) + (B₀ : ℝ) * x) =
        (PMModel.mk l r fam hn).ev x :=
  keyLadderFrom_local F.rowFam H lo hi (fun q => keyDensityCount F q (size q)) hl hlr hfree hcut
    (fun q => keyDensityCount_affine F q (size q) hl hlr hfree) A₀ B₀

/-- The key model gives the count after subtracting infinity at every rational prime
ratio, including at structural breaks. -/
theorem readN_key_close_withoutInf {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
    (kind : InfKind K) (F : NodeFamily) {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (h h' : ℕ) (w : ℤ) :
    let q := qvec F.rowFam ((p : ℚ) / n)
    (∀ s : TyBits F.rowFam, rcnt (LstOf F q s h) w = rcnt (LstOf F q s h') w) →
    |((readN (URTable v) (URInfTable v) kind F n p h w : ℝ) -
      (rcnt (readInfRungs (URInfTable v) kind F n p h) w : ℝ)) -
      n * keyDensityCount F q h' ((p : ℝ) / n) w| ≤
      2 * (∑ s : TyBits F.rowFam, (rcnt (LstOf F q s h') w : ℝ)) +
      (if F.reflection = true then (rcnt (classRungs (URTable v) F n p h 0) w : ℝ) else 0) := by
  classical
  intro q hstable
  let x : ℚ := (p : ℚ) / n
  let R := fun s : TyBits F.rowFam => (rcnt (LstOf F q s h') w : ℝ)
  let W := fun s : TyBits F.rowFam => (spec F.rowFam q s).lenR (x : ℝ)
  let D := fun s : TyBits F.rowFam => ((typeSet F.rowFam n p s).card : ℝ) - n * W s
  let infCount : ℝ := rcnt (readInfRungs (URInfTable v) kind F n p h) w
  let ramCount : ℝ := if F.reflection = true then (rcnt (classRungs (URTable v) F n p h 0) w : ℝ) else 0
  have hD (s : TyBits F.rowFam) : |D s| ≤ 2 := by
    simpa only [D, W, IntervalSpec.lenR_cast] using typeCnt_close (G := F.rowFam) (p := p) hn s
  have hR (s : TyBits F.rowFam) : 0 ≤ R s := Nat.cast_nonneg _
  have hx : (x : ℝ) = (p : ℝ) / n := by simp [x]
  have hdec : (readN (URTable v) (URInfTable v) kind F n p h w : ℝ) =
      infCount + ramCount + ∑ s : TyBits F.rowFam, ((typeSet F.rowFam n p s).card : ℝ) * R s := by
    have e (s : TyBits F.rowFam) :
        rcnt (LstOf F (qvec F.rowFam ((p : ℚ) / n)) s h) w =
          rcnt (LstOf F q s h') w := hstable s
    rw [readN_decomp kind F h hn hp]
    by_cases hr : F.reflection = true <;>
      simp only [e, R, infCount, ramCount, hr, ite_true, ite_false] <;> push_cast <;> rfl
  have hsum : |∑ s : TyBits F.rowFam, D s * R s| ≤ 2 * ∑ s, R s := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [abs_mul, abs_of_nonneg (hR s)]
    exact mul_le_mul_of_nonneg_right (hD s) (hR s)
  have he : ((readN (URTable v) (URInfTable v) kind F n p h w : ℝ) - infCount) -
      n * keyDensityCount F q h' ((p : ℝ) / n) w =
      ramCount + ∑ s : TyBits F.rowFam, D s * R s := by
    rw [hdec, ← hx]
    unfold keyDensityCount D W R
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  have hRam : 0 ≤ ramCount := by unfold ramCount; split <;> positivity
  rw [he, abs_le]
  change -(2 * (∑ s : TyBits F.rowFam, R s) + ramCount) ≤
      ramCount + (∑ s : TyBits F.rowFam, D s * R s) ∧ _
  exact ⟨by linarith [(abs_le.mp hsum).1], by linarith [(abs_le.mp hsum).2]⟩

/-- The count comparison including the infinity count on the error side. -/
theorem readN_key_close {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
    (kind : InfKind K) (F : NodeFamily) {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (h h' : ℕ) (w : ℤ) :
    let q := qvec F.rowFam ((p : ℚ) / n)
    (∀ s : TyBits F.rowFam, rcnt (LstOf F q s h) w = rcnt (LstOf F q s h') w) →
    |(readN (URTable v) (URInfTable v) kind F n p h w : ℝ) -
      n * keyDensityCount F q h' ((p : ℝ) / n) w| ≤
      2 * (∑ s : TyBits F.rowFam, (rcnt (LstOf F q s h') w : ℝ)) +
      (if F.reflection = true then (rcnt (classRungs (URTable v) F n p h 0) w : ℝ) else 0) +
      (rcnt (readInfRungs (URInfTable v) kind F n p h) w : ℝ) := by
  classical
  intro q hs
  let i : ℝ := rcnt (readInfRungs (URInfTable v) kind F n p h) w
  have he := abs_le.mp (readN_key_close_withoutInf (v := v) kind F hn hp h h' w hs)
  have hi : 0 ≤ i := Nat.cast_nonneg _
  rw [abs_le]
  exact ⟨by unfold i at hi; linarith [he.1], by linarith [he.2]⟩

end CatalanCore.Uniform.Content.Generic.UR
