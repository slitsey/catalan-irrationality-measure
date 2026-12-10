module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLookupBasis
public import CatalanCore.Uniform.Content.Generic.UR.BetaAtomIdx

/-! # Beta shared lookup: an atom is an integer dot product with the window basis

`betaAtom_dot` is the run-level counterpart of `valR_rowAtom`/`valR_combAtom`/`betaB0RowVal`
(BetaB0Unfold, BetaB0RowKit): for every cut order `π` and every Euler atom `A`, on a window whose
basis is `b` (`BetaBasisOK`), `compileAtI` of the atom expression is the single run
`dotF (atomWeights π A) b`.  The weights are the telescoped rule (lengths `E_{m+1} - E_m`, the
ends `0` and `p`, the cuts in the order `π`, the four bounds), so no atom `GExpr` is ever built
on the fast path.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric
open CatalanCore.Uniform.Content.Generic.UR.IntEval

noncomputable section

def smulF (z : ℤ) (f : F) : F := (z * f.1, z * f.2)

/-- `Σ zᵢ fᵢ` over the common prefix. -/
def dotF : List ℤ → List F → F
  | z :: zs, f :: fs => addF (smulF z f) (dotF zs fs)
  | _, _ => ((0 : ℤ), (0 : ℤ))

/-- The weight vector of an atom at the cut order `π`, in the basis order `[P, M, R₀, …, R₆]`. -/
def atomWeights (π : List (Fin 4)) (A : BetaEulerAtom) : List ℤ :=
  let w := A.lengthWeight
  let b := A.boundWeight
  let c0 := (π[0]?.getD 0).val
  let c1 := (π[1]?.getD 0).val
  let c2 := (π[2]?.getD 0).val
  let c3 := (π[3]?.getD 0).val
  let cutW : ℕ → ℤ := fun k =>
    (if c0 = k then w 0 - w 1 else 0) + (if c1 = k then w 1 - w 2 else 0) +
    (if c2 = k then w 2 - w 3 else 0) + (if c3 = k then w 3 - w 4 else 0)
  [A.constant + w 4 + b 1 + b 2, b 3, cutW 0, cutW 1, cutW 2, cutW 3, b 0, -b 2, -b 1]

/-! ### Single-run compiles of the pieces -/

section pieces

variable (D : ℕ) (env : List ℤ) {lo hi : Pt}

theorem cD_betaC_int (z : ℤ) : cD D (betaC (z : ℚ)) env = some (z * (D : ℤ)) := by
  simp [cD, betaC, Nat.mod_one, ICoeff.eval]

theorem betaAff_int_const (hlt : lo.lt hi = true) (z : ℤ) :
    compileAtI D env lo hi (betaAff 0 (z : ℚ) 0) =
      some [⟨lo, hi, ((0 : ℤ), z * (D : ℤ))⟩] := by
  apply compileAtI_affine_const D env hlt
  · simpa using cD_betaC_int D env 0
  · exact cD_betaC_int D env z

theorem betaAff_half_const (hlt : lo.lt hi = true) (hD : D % 2 = 0) :
    compileAtI D env lo hi (betaAff 0 (1 / 2) (1 / 2)) =
      some [⟨lo, hi, ((0 : ℤ), ((D / 2 : ℕ) : ℤ))⟩] := by
  apply compileAtI_affine_const D env hlt
  · simpa using cD_betaC_int D env 0
  · simp [cD, betaC, hD, ICoeff.eval]
    simp [show Int.sign 2 = 1 from rfl]

theorem scaleF_int (z : ℤ) (f : F) : scaleF (z : ℚ) f = some (z * f.1, z * f.2) := by
  simp [scaleF, mul_comm]

theorem scaleF_neg_one (f : F) : scaleF (-1) f = some (-f.1, -f.2) := by
  have := scaleF_int (-1) f
  simpa using this

theorem betaSumE_const (hlt : lo.lt hi = true) (l : List GExpr) (vs : List F)
    (h : List.Forall₂ (fun e v => compileAtI D env lo hi e = some [⟨lo, hi, v⟩]) l vs) :
    compileAtI D env lo hi (betaSumE l) =
      some [⟨lo, hi, vs.foldr addF ((0 : ℤ), (0 : ℤ))⟩] := by
  induction h with
  | nil =>
    simp [betaSumE, betaZeroE_compile, single_of_lt hlt]
  | cons hx _ ih =>
    exact compileAtI_add_const D env hlt _ _ _ _ hx ih

theorem forall₂_ofFn {α β : Type} (P : α → β → Prop) {n : ℕ} (f : Fin n → α) (g : Fin n → β)
    (h : ∀ i, P (f i) (g i)) : List.Forall₂ P (List.ofFn f) (List.ofFn g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih _ _ (fun i => h i.succ))

theorem forall₂_append' {α β : Type} {P : α → β → Prop} :
    ∀ {l1 l2 : List α} {m1 m2 : List β}, List.Forall₂ P l1 m1 → List.Forall₂ P l2 m2 →
      List.Forall₂ P (l1 ++ l2) (m1 ++ m2)
  | _, _, _, _, .nil, h2 => by simpa using h2
  | _, _, _, _, .cons h t, h2 => .cons h (forall₂_append' t h2)

end pieces

/-! ### The atom -/

theorem betaAtom_dot (S : BetaScheme) (D : ℕ) (env : List ℤ) {lo hi : Pt}
    (hlt : lo.lt hi = true) (b : List F) (hb : BetaBasisOK S D env lo hi b)
    (π : List (Fin 4)) (A : BetaEulerAtom) :
    compileAtI D env lo hi (betaAtomExpr S π A) = some [⟨lo, hi, dotF (atomWeights π A) b⟩] := by
  obtain ⟨hD, rs, hlen, rfl, hR⟩ := hb
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, rfl⟩ : ∃ r0 r1 r2 r3 r4 r5 r6 : F,
      rs = [r0, r1, r2, r3, r4, r5, r6] := by
    match rs, hlen with
    | [r0, r1, r2, r3, r4, r5, r6], _ => exact ⟨_, _, _, _, _, _, _, rfl⟩
  set Rl : List F := [r0, r1, r2, r3, r4, r5, r6] with hRl
  let E : ℕ → F := fun m => if m = 0 then ((0 : ℤ), (0 : ℤ)) else if m = 5 then ((0 : ℤ), (D : ℤ))
    else Rl.getD ((π[m - 1]?.getD 0).val) ((0 : ℤ), (0 : ℤ))
  have hE : ∀ m, compileAtI D env lo hi (betaEndE S π m) = some [⟨lo, hi, E m⟩] := by
    intro m
    unfold betaEndE
    by_cases h0 : m = 0
    · simp only [h0, ite_true, E]
      rw [betaZeroE_compile, single_of_lt hlt]
    · by_cases h5 : m = 5
      · simp only [h5, ite_true, E]
        have := betaAff_int_const D env hlt 1
        simpa using this
      · simp only [h5, h0, ite_false, E]
        unfold betaCutE
        exact hR _
  have hLen : ∀ i : Fin 5, compileAtI D env lo hi (betaLenE S π i) =
      some [⟨lo, hi, addF (E (i.val + 1)) (-(E i.val).1, -(E i.val).2)⟩] := fun i =>
    compileAtI_add_const D env hlt _ _ _ _ (hE _)
      (compileAtI_scale_const D env lo hi (-1) _ _ _ (hE _) (scaleF_neg_one _))
  have hLenS : ∀ i : Fin 5, compileAtI D env lo hi
      (GExpr.scale (A.lengthWeight i : ℚ) (betaLenE S π i)) =
      some [⟨lo, hi, smulF (A.lengthWeight i)
        (addF (E (i.val + 1)) (-(E i.val).1, -(E i.val).2))⟩] := fun i =>
    compileAtI_scale_const D env lo hi _ _ _ _ (hLen i) (scaleF_int _ _)
  let scV : BetaSC → F := fun c =>
    addF ((0 : ℤ), c.u * (D : ℤ)) (smulF c.ε (Rl.getD c.κ.val ((0 : ℤ), (0 : ℤ))))
  have hSC : ∀ c : BetaSC, compileAtI D env lo hi (betaScE S c) = some [⟨lo, hi, scV c⟩] := fun c =>
    compileAtI_add_const D env hlt _ _ _ _ (betaAff_int_const D env hlt c.u)
      (compileAtI_scale_const D env lo hi _ _ _ _ (hR c.κ) (scaleF_int _ _))
  let BV : Fin 4 → F := ![scV (betaPlusSC 0), scV (betaPlusSC 1), scV (betaPlusSC 2),
    ((0 : ℤ), ((D / 2 : ℕ) : ℤ))]
  have hB : ∀ j : Fin 4, compileAtI D env lo hi (betaBoundE S j) = some [⟨lo, hi, BV j⟩] := by
    intro j
    fin_cases j
    · exact hSC _
    · exact hSC _
    · exact hSC _
    · exact betaAff_half_const D env hlt hD
  have hBS : ∀ j : Fin 4, compileAtI D env lo hi
      (GExpr.scale (A.boundWeight j : ℚ) (betaBoundE S j)) =
      some [⟨lo, hi, smulF (A.boundWeight j) (BV j)⟩] := fun j =>
    compileAtI_scale_const D env lo hi _ _ _ _ (hB j) (scaleF_int _ _)
  unfold betaAtomExpr
  rw [betaSumE_const D env hlt _
    (((0 : ℤ), A.constant * (D : ℤ)) ::
        (List.ofFn fun i : Fin 5 => smulF (A.lengthWeight i)
          (addF (E (i.val + 1)) (-(E i.val).1, -(E i.val).2))) ++
      (List.ofFn fun j : Fin 4 => smulF (A.boundWeight j) (BV j)))
    (forall₂_append'
      (List.Forall₂.cons (betaAff_int_const D env hlt A.constant)
        (forall₂_ofFn (fun e v => compileAtI D env lo hi e = some [⟨lo, hi, v⟩])
          (fun i : Fin 5 => GExpr.scale (A.lengthWeight i : ℚ) (betaLenE S π i))
          (fun i : Fin 5 => smulF (A.lengthWeight i)
            (addF (E (i.val + 1)) (-(E i.val).1, -(E i.val).2))) hLenS))
      (forall₂_ofFn (fun e v => compileAtI D env lo hi e = some [⟨lo, hi, v⟩])
        (fun j : Fin 4 => GExpr.scale (A.boundWeight j : ℚ) (betaBoundE S j))
        (fun j : Fin 4 => smulF (A.boundWeight j) (BV j)) hBS))]
  have hE0 : E 0 = ((0 : ℤ), (0 : ℤ)) := by simp [E]
  have hE1 : E 1 = Rl.getD (π[0]?.getD 0).val ((0 : ℤ), (0 : ℤ)) := by simp [E]
  have hE2 : E 2 = Rl.getD (π[1]?.getD 0).val ((0 : ℤ), (0 : ℤ)) := by simp [E]
  have hE3 : E 3 = Rl.getD (π[2]?.getD 0).val ((0 : ℤ), (0 : ℤ)) := by simp [E]
  have hE4 : E 4 = Rl.getD (π[3]?.getD 0).val ((0 : ℤ), (0 : ℤ)) := by simp [E]
  have hE5 : E 5 = ((0 : ℤ), (D : ℤ)) := by simp [E]
  have hsel : ∀ (c : Fin 4) (y : ℤ),
      y * (Rl.getD c.val ((0 : ℤ), (0 : ℤ))).1 =
        (if c.val = 0 then y else 0) * r0.1 + (if c.val = 1 then y else 0) * r1.1 +
        (if c.val = 2 then y else 0) * r2.1 + (if c.val = 3 then y else 0) * r3.1 ∧
      y * (Rl.getD c.val ((0 : ℤ), (0 : ℤ))).2 =
        (if c.val = 0 then y else 0) * r0.2 + (if c.val = 1 then y else 0) * r1.2 +
        (if c.val = 2 then y else 0) * r2.2 + (if c.val = 3 then y else 0) * r3.2 := by
    intro c y
    fin_cases c <;> simp [hRl]
  have hBV0 : BV 0 = addF ((0 : ℤ), 0 * (D : ℤ)) (smulF 1 r4) := rfl
  have hBV1 : BV 1 = addF ((0 : ℤ), 1 * (D : ℤ)) (smulF (-1) r6) := rfl
  have hBV2 : BV 2 = addF ((0 : ℤ), 1 * (D : ℤ)) (smulF (-1) r5) := rfl
  have hBV3 : BV 3 = ((0 : ℤ), ((D / 2 : ℕ) : ℤ)) := rfl
  have hdot : ∀ ws, dotF ws Rl = dotF ws [r0, r1, r2, r3, r4, r5, r6] := fun ws => by rw [hRl]
  congr 3
  refine Prod.ext ?_ ?_
  · simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
      List.cons_append, List.nil_append, dotF, atomWeights, addF, smulF,
      hdot, hBV0, hBV1, hBV2, hBV3, Fin.val_succ, Fin.val_zero, Nat.reduceAdd, zero_add, hE0, hE1, hE2,
      hE3, hE4, hE5, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, Fin.isValue]
    linear_combination (hsel (π[0]?.getD 0) (A.lengthWeight 0 - A.lengthWeight 1)).1 +
      (hsel (π[1]?.getD 0) (A.lengthWeight 1 - A.lengthWeight 2)).1 +
      (hsel (π[2]?.getD 0) (A.lengthWeight 2 - A.lengthWeight 3)).1 +
      (hsel (π[3]?.getD 0) (A.lengthWeight 3 - A.lengthWeight 4)).1
  · simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
      List.cons_append, List.nil_append, dotF, atomWeights, addF, smulF,
      hdot, hBV0, hBV1, hBV2, hBV3, Fin.val_succ, Fin.val_zero, Nat.reduceAdd, zero_add, hE0, hE1, hE2,
      hE3, hE4, hE5, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, Fin.isValue]
    linear_combination (hsel (π[0]?.getD 0) (A.lengthWeight 0 - A.lengthWeight 1)).2 +
      (hsel (π[1]?.getD 0) (A.lengthWeight 1 - A.lengthWeight 2)).2 +
      (hsel (π[2]?.getD 0) (A.lengthWeight 2 - A.lengthWeight 3)).2 +
      (hsel (π[3]?.getD 0) (A.lengthWeight 3 - A.lengthWeight 4)).2

end

end CatalanCore.Uniform.Content.Generic.UR
