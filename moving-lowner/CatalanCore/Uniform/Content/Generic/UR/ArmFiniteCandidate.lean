module

public import CatalanCore.Uniform.Content.Generic.UR.LownerFibreCopied
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaFibreRank
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaFibreSpaces
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaRectangleClasses
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLevelBasis

@[expose] public section

/-! The finite C13 determinant arguments, with their prime-class inputs supplied by the
guarded formula. These are the rectangle, first-nullity and restricted-gain sections of
RowLownerRankLayers, independent of its translated segment profile. -/

namespace CatalanCore.Uniform.Content.Generic.UR

open Copied

open Finset Matrix HOL


section CompiledRectangle

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

local notation "k" => IsLocalRing.ResidueField R
local notation "P" => algebraMap R K ϖ
local notation "re" => IsLocalRing.residue R

private theorem armFiniteProjectRestrictMem {s : Type*} [DecidableEq s] {h : ℕ}
    (label : Fin h → s) (t : s) (U : Submodule k ({i : Fin h // label i = t} → k))
    {y : Fin h → R}
    (hy : re ∘ lownerLambdaClassProject label y t ∈ U.map (lownerLambda_extend_fibre label t)) :
    (fun i : {i : Fin h // label i = t} => re (y i.val)) ∈ U := by
  obtain ⟨z, hz, he⟩ := Submodule.mem_map.mp hy
  have h : z = fun i : {i : Fin h // label i = t} => re (y i.val) := by
    funext i
    have hh := congrFun he i.val
    simpa [lownerLambda_extend_fibre, lownerLambdaClassProject, i.property] using hh
  rwa [h] at hz

/-- Assemble the held translated fibre spaces. The local hypothesis is on
    the chosen lifts and therefore permits a supported early pair. -/
private theorem armFiniteRectangle {p d : ℕ} (hp : p.Prime)
    (hpv : PAdicVal v p) (hϖ : Irreducible ϖ) (hP : v P = 1)
    (hvR : ∀ z : R, 0 ≤ v (algebraMap R K z))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (hκ : F.PolarDepth v P d)
    (hA : ∀ i j, 0 ≤ v (F.normA P d i j)) (V : ℤ → ℚ)
    (hV : ∀ t (ht : t ∈ F.nodes),
      lownerResidue hR (P ^ d * F.f t) (hκ.1 t ht) = lownerQDigit k (V t)) :
    let row := fun i : Fin F.n => lownerLambdaLabel hp.pos (F.xs i)
    let col := fun j : Fin F.n => lownerLambdaLabel hp.pos (F.ys j)
    let A := lownerIntegralMatrix hR (F.normA P d) hA
    let T := fun s => A.submatrix (fun i : {i : Fin F.n // row i = s} => i.val)
      (fun j : {j : Fin F.n // col j = s} => j.val)
    ∀ (Y : ∀ s : Fin p, Submodule k ({i : Fin F.n // row i = s} → k))
      (X : ∀ s : Fin p, Submodule k ({j : Fin F.n // col j = s} → k)),
    (∀ s, Y s ≤ ((T s).map re).transpose.mulVecLin.ker) →
    (∀ s, X s ≤ ((T s).map re).mulVecLin.ker) →
    ∀ ℓ : LownerLambdaMomentLine k,
    (∀ s y, y ∈ Y s → ℓ.Holds (∑ i, y i)
      (∑ i, lownerQDigit k (V (F.xs i.val)) * y i)) →
    (∀ s x, x ∈ X s → ℓ.Holds (∑ j, x j)
      (∑ j, lownerQDigit k (V (F.ys j.val)) * x j)) →
    (∀ s (y : {i : Fin F.n // row i = s} → R) (x : {j : Fin F.n // col j = s} → R),
      re ∘ y ∈ Y s → re ∘ x ∈ X s →
        (2 : WithTop ℤ) ≤ v (algebraMap R K (y ⬝ᵥ (T s *ᵥ x)))) →
    ((((∑ s, (Module.finrank k (Y s) + Module.finrank k (X s)) : ℕ) : ℤ) -
        ((d + 1) * F.n : ℕ) : ℤ) : WithTop ℤ) ≤ v F.lowner.det := by
  classical
  dsimp only
  intro Y X hY hX ℓ hLY hLX hsame
  let row := fun i : Fin F.n => lownerLambdaLabel hp.pos (F.xs i)
  let col := fun j : Fin F.n => lownerLambdaLabel hp.pos (F.ys j)
  let A := lownerIntegralMatrix hR (F.normA P d) hA
  let T := fun s => A.submatrix (fun i : {i : Fin F.n // row i = s} => i.val)
    (fun j : {j : Fin F.n // col j = s} => j.val)
  let Ya := fun s => (Y s).map (lownerLambda_extend_fibre row s)
  let Xa := fun s => (X s).map (lownerLambda_extend_fibre col s)
  have off (i j : Fin F.n) (h : row i ≠ col j) : (A.map re) i j = 0 := by
    apply lownerFirstDigit_across hpv hP hvR hR F d hκ hA i j
    intro hh
    apply h
    apply (lownerLambda_label_eq_iff hp.pos).mpr
    rw [lownerLambda_label_cast hp.pos]
    exact hh
  have hYa (s : Fin p) : Ya s ≤ (A.map re).transpose.mulVecLin.ker :=
    lownerLambda_extend_fibre_kernel (A.map re).transpose col row
      (fun i j h => off j i h.symm) s (Y s) (hY s)
  have hXa (s : Fin p) : Xa s ≤ (A.map re).mulVecLin.ker :=
    lownerLambda_extend_fibre_kernel (A.map re) row col off s (X s) (hX s)
  have had (i j : Fin F.n) : algebraMap R K (A i j) = F.normA P d i j :=
    congrFun (congrFun (lownerIntegralMatrix_map hR (F.normA P d) hA) i) j
  have hpair (s t : Fin p) (y x : Fin F.n → R)
      (hy : re ∘ lownerLambdaClassProject row y s ∈ Ya s)
      (hx : re ∘ lownerLambdaClassProject col x t ∈ Xa t) :
      (2 : WithTop ℤ) ≤ v (algebraMap R K
        (lownerLambdaClassProject row y s ⬝ᵥ A *ᵥ lownerLambdaClassProject col x t)) := by
    let yr := fun i : {i : Fin F.n // row i = s} => y i.val
    let xr := fun j : {j : Fin F.n // col j = t} => x j.val
    have hyr : re ∘ yr ∈ Y s := by
      exact armFiniteProjectRestrictMem row s (Y s) hy
    have hxr : re ∘ xr ∈ X t := by
      exact armFiniteProjectRestrictMem col t (X t) hx
    rw [lownerLambda_project_pair]
    by_cases hst : s = t
    · subst t
      have he := hsame s yr xr hyr hxr
      simpa [T, yr, xr, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using he
    · simp_rw [had]
      exact lownerLambda_cross_fibre_pairing hp hpv hϖ hP hvR hR F hκ V hV s t hst
        yr xr ℓ (hLY s _ hyr) (hLX t _ hxr)
  obtain ⟨L, Q, rows, cols, hr, hc, hL, hQ, hrows, hcols, htwo⟩ :=
    lownerLambda_rectangle_basis_by_classes A row col Ya Xa hYa hXa
      (fun s _ hy => lownerLambda_extend_fibre_support row s (Y s) hy)
      (fun s _ hx => lownerLambda_extend_fibre_support col s (X s) hx) hpair
  have hrows' : rows.card = ∑ s, Module.finrank k (Y s) :=
    hr.trans (Finset.sum_congr rfl fun s _ => lownerLambda_extend_fibre_finrank row s (Y s))
  have hcols' : cols.card = ∑ s, Module.finrank k (X s) :=
    hc.trans (Finset.sum_congr rfl fun s _ => lownerLambda_extend_fibre_finrank col s (X s))
  have hgain := lownerLevelBasis_det hϖ hP hvR A L Q rows cols hL hQ hrows hcols htwo
  rw [hrows', hcols', lownerIntegralMatrix_map] at hgain
  have hcast (n : ℕ) : ((n : ℤ) : WithTop ℤ) = (n : WithTop ℤ) := rfl
  exact lownerUnscaleBound hP F d (∑ s, (Module.finrank k (Y s) + Module.finrank k (X s)))
    (by simpa only [Finset.sum_add_distrib, Nat.cast_add, WithTop.coe_add, hcast] using hgain)

end CompiledRectangle

section FirstNullity

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

local notation "k" => IsLocalRing.ResidueField R
local notation "P" => algebraMap R K ϖ

/-- Certified fibre nullities add on the full square. Assigning zero
to an exceptional fibre still gives a valid finite lower bound. -/
theorem armFiniteFirstNullity {p d : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v P = 1)
    (hvR : ∀ z : R, 0 ≤ v (algebraMap R K z))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (hκ : F.PolarDepth v P d)
    (hA : ∀ i j, 0 ≤ v (F.normA P d i j)) (score : Fin p → ℕ) :
    let row := fun i : Fin F.n => lownerLambdaLabel hp.pos (F.xs i)
    let col := fun j : Fin F.n => lownerLambdaLabel hp.pos (F.ys j)
    let B := lownerFirstDigit hR F d hA
    (∀ s : Fin p, score s ≤ Module.finrank k ((B.submatrix
      (fun i : {i : Fin F.n // row i = s} => i.val)
      (fun j : {j : Fin F.n // col j = s} => j.val)).mulVecLin.ker)) →
    ((((∑ s, score s : ℕ) : ℤ) - ((d + 1) * F.n : ℕ) : ℤ) : WithTop ℤ) ≤ v F.lowner.det := by
  classical
  dsimp only
  let row := fun i : Fin F.n => lownerLambdaLabel hp.pos (F.xs i)
  let col := fun j : Fin F.n => lownerLambdaLabel hp.pos (F.ys j)
  let B := lownerFirstDigit hR F d hA
  intro hscore
  have off (i j : Fin F.n) (h : row i ≠ col j) : B i j = 0 := by
    apply lownerFirstDigit_across hpv hP hvR hR F d hκ hA i j
    intro hh
    apply h
    apply (lownerLambda_label_eq_iff hp.pos).mpr
    rw [lownerLambda_label_cast hp.pos]
    exact hh
  have hsum := lownerLambda_block_finrank_ker B row col off
  have hs : (∑ s, score s) ≤ Module.finrank k B.mulVecLin.ker := by
    rw [hsum]
    exact Finset.sum_le_sum fun s _ => hscore s
  have hb := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hb
  have hd : (∑ s, score s) ≤ F.n - B.rank := by omega
  refine le_trans (WithTop.coe_le_coe.mpr (sub_le_sub_right ?_ _))
    (lownerFirstDigit_det hϖ hP hvR hR F d hA)
  exact_mod_cast hd

end FirstNullity

section RestrictedGain

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

local notation "k" => IsLocalRing.ResidueField R
local notation "P" => algebraMap R K ϖ
local notation "re" => IsLocalRing.residue R

/-- Assemble local restricted gains at one common level on the full
frame, allowing a zero score on every discarded residue. -/
theorem armFiniteRestrictedGain {p d : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v P = 1)
    (hvR : ∀ z : R, 0 ≤ v (algebraMap R K z))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (hκ : F.PolarDepth v P d)
    (hA : ∀ i j, 0 ≤ v (F.normA P d i j)) (V : ℤ → ℚ)
    (hV : ∀ t (ht : t ∈ F.nodes),
      lownerResidue hR (P ^ d * F.f t) (hκ.1 t ht) = lownerQDigit k (V t))
    (ℓ : LownerLambdaMomentLine k) (score : Fin p → ℕ) :
    let row := fun i : Fin F.n => lownerLambdaLabel hp.pos (F.xs i)
    let col := fun j : Fin F.n => lownerLambdaLabel hp.pos (F.ys j)
    let A := lownerIntegralMatrix hR (F.normA P d) hA
    let T := fun s => A.submatrix (fun i : {i : Fin F.n // row i = s} => i.val)
      (fun j : {j : Fin F.n // col j = s} => j.val)
    (∀ s : Fin p, score s = 0 ∨
      ∃ Y : Submodule k ({i : Fin F.n // row i = s} → k),
      ∃ X : Submodule k ({j : Fin F.n // col j = s} → k),
      Y ≤ ((T s).map re).transpose.mulVecLin.ker ∧
      X ≤ ((T s).map re).mulVecLin.ker ∧ score s ≤ Module.finrank k Y + Module.finrank k X ∧
      (∀ y ∈ Y, ℓ.Holds (∑ i, y i) (∑ i, lownerQDigit k (V (F.xs i.val)) * y i)) ∧
      (∀ x ∈ X, ℓ.Holds (∑ j, x j) (∑ j, lownerQDigit k (V (F.ys j.val)) * x j)) ∧
      (∀ y x, re ∘ y ∈ Y → re ∘ x ∈ X →
        (2 : WithTop ℤ) ≤ v (algebraMap R K (y ⬝ᵥ (T s *ᵥ x))))) →
    ((((∑ s, score s : ℕ) : ℤ) - ((d + 1) * F.n : ℕ) : ℤ) : WithTop ℤ) ≤ v F.lowner.det := by
  classical
  dsimp only
  intro hs
  let row := fun i : Fin F.n => lownerLambdaLabel hp.pos (F.xs i)
  let col := fun j : Fin F.n => lownerLambdaLabel hp.pos (F.ys j)
  let A := lownerIntegralMatrix hR (F.normA P d) hA
  let r (s : Fin p) := {i : Fin F.n // row i = s}
  let c (s : Fin p) := {j : Fin F.n // col j = s}
  let T (s : Fin p) := A.submatrix (fun i : r s => i.val) (fun j : c s => j.val)
  have hh (s : Fin p) :
      ∃ (Y : Submodule k (r s → k)) (X : Submodule k (c s → k)),
      Y ≤ ((T s).map re).transpose.mulVecLin.ker ∧
      X ≤ ((T s).map re).mulVecLin.ker ∧ score s ≤ Module.finrank k Y + Module.finrank k X ∧
      (∀ y ∈ Y, ℓ.Holds (∑ i, y i) (∑ i, lownerQDigit k (V (F.xs i.val)) * y i)) ∧
      (∀ x ∈ X, ℓ.Holds (∑ j, x j) (∑ j, lownerQDigit k (V (F.ys j.val)) * x j)) ∧
      (∀ y x, re ∘ y ∈ Y → re ∘ x ∈ X →
        (2 : WithTop ℤ) ≤ v (algebraMap R K (y ⬝ᵥ (T s *ᵥ x)))) := by
    rcases hs s with h | h
    · refine ⟨⊥,⊥,bot_le,bot_le,by simp [h],?_,?_,?_⟩
      · intro y hy
        have he : y = 0 := by simpa using hy
        simp [he,LownerLambdaMomentLine.Holds]
      · intro x hx
        have he : x = 0 := by simpa using hx
        simp [he,LownerLambdaMomentLine.Holds]
      · intro y x hy hx
        have hy' : re ∘ y = 0 := by simpa using hy
        have hx' : re ∘ x = 0 := by simpa using hx
        apply lownerLambda_zero_left_pair_val hϖ hP hvR hR (T s) y x (fun i => congrFun hy' i)
        intro i
        rw [RingHom.map_mulVec,hx',Matrix.mulVec_zero]
        rfl
    · exact h
  choose Y X hY hX hd hLY hLX hPair using hh
  have h := armFiniteRectangle hp hpv hϖ hP hvR hR F hκ hA V hV Y X hY hX ℓ hLY hLX hPair
  have hsum : (∑ s, score s) ≤ ∑ s, (Module.finrank k (Y s) + Module.finrank k (X s)) :=
    Finset.sum_le_sum fun i _ => hd i
  refine le_trans (WithTop.coe_le_coe.mpr (sub_le_sub_right ?_ _)) h
  exact_mod_cast hsum

end RestrictedGain

#print axioms armFiniteFirstNullity

#print axioms armFiniteRestrictedGain

end CatalanCore.Uniform.Content.Generic.UR
