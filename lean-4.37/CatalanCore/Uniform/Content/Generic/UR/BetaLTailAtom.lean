module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLookupAtom
public import CatalanCore.Uniform.Content.Machine.IntEval.IntTailDenote5

/-! # Beta lookup tail, the atom identity on series

`atom_plain`: on a window where the seven residue series are single pieces, the plain series of an atom
expression is one piece whose score is the weight-dot product of the basis scores (the tail
analogue of `betaAtom_dot`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric TailCompiler

/-- The score of `p` (one unit of the scale). -/
def Pq : Score := ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩⟩

/-- The weight-dot product of plain scores. -/
def scDotQ : List ℤ → List Score → Score
  | z :: zs, s :: ss => (s.scale (z : ℚ)).add (scDotQ zs ss)
  | _, _ => Score.zero

section eval

variable (P : ℚ) (env : List Poly) (q : Span) (hq : q.lower < q.upper)

theorem ev_zeroE : scoreSeries P env q betaZeroE = some (onePiece q Score.zero) := by
  simp [betaZeroE, scoreSeries, coeffPoly, indexPoly, Poly.scale, Score.zero, Poly.zero, Poly.const]

theorem ev_aff0 (c o : ℚ) : scoreSeries P env q (betaAff 0 c o) = some (onePiece q (Pq.scale c)) := by
  apply score_affine_one
  · simp [betaC, coeffPoly, indexPoly, Poly.scale, Poly.const, Pq, Score.scale]
  · simp [betaC, coeffPoly, indexPoly, Poly.scale, Poly.const, Pq, Score.scale]
  
theorem betaSumE_plain (hq : q.lower < q.upper) (l : List GExpr) (vs : List Score)
    (h : List.Forall₂ (fun e v => scoreSeries P env q e = some (onePiece q v)) l vs) :
    scoreSeries P env q (betaSumE l) = some (onePiece q (vs.foldr Score.add Score.zero)) := by
  induction h with
  | nil => simpa [betaSumE] using ev_zeroE P env q
  | cons hx _ ih => exact score_add_one P env q hq _ _ _ _ hx ih

end eval


section atom

variable (S : BetaScheme) (P : ℚ) (env : List Poly) (q : Span) (r0 r1 r2 r3 r4 r5 r6 : Score)

theorem atom_plain (hq : q.lower < q.upper)
    (hres : ∀ κ : Fin 7, residueSeries P env q (betaForm S κ) =
      some [⟨q, ([r0, r1, r2, r3, r4, r5, r6] : List Score).getD κ.val Score.zero⟩])
    (π : List (Fin 4)) (A : BetaEulerAtom) :
    scoreSeries P env q (betaAtomExpr S π A) =
      some (onePiece q (scDotQ (atomWeights π A)
        [Pq, Pq.scale (1 / 2), r0, r1, r2, r3, r4, r5, r6])) := by
  set Rl : List Score := [r0, r1, r2, r3, r4, r5, r6] with hRl
  let E : ℕ → Score := fun m => if m = 0 then Score.zero else if m = 5 then Pq.scale 1
    else Rl.getD ((π[m - 1]?.getD 0).val) Score.zero
  have hE : ∀ m, scoreSeries P env q (betaEndE S π m) = some (onePiece q (E m)) := by
    intro m
    unfold betaEndE
    by_cases h0 : m = 0
    · simp only [h0, ite_true, E]; exact ev_zeroE P env q
    · by_cases h5 : m = 5
      · simp only [h5, h0, ite_true, ite_false, E]; exact ev_aff0 P env q 1 0
      · simp only [h5, h0, ite_false, E]
        unfold betaCutE betaRes
        have := hres (Fin.castLE (by norm_num) (π[m - 1]?.getD 0))
        simpa [scoreSeries, Fin.castLE, onePiece] using this
  have hLen : ∀ i : Fin 5, scoreSeries P env q (betaLenE S π i) =
      some (onePiece q ((E (i.val + 1)).add ((E i.val).scale (-1)))) := fun i =>
    score_add_one P env q hq _ _ _ _ (hE _) (score_scale_one P env q _ _ _ (hE _))
  have hLenS : ∀ i : Fin 5, scoreSeries P env q (GExpr.scale (A.lengthWeight i : ℚ) (betaLenE S π i)) =
      some (onePiece q (((E (i.val + 1)).add ((E i.val).scale (-1))).scale (A.lengthWeight i : ℚ))) :=
    fun i => score_scale_one P env q _ _ _ (hLen i)
  let scV : BetaSC → Score := fun c =>
    (Pq.scale (c.u : ℚ)).add ((Rl.getD c.κ.val Score.zero).scale (c.ε : ℚ))
  have hSC : ∀ c : BetaSC, scoreSeries P env q (betaScE S c) = some (onePiece q (scV c)) := fun c =>
    score_add_one P env q hq _ _ _ _ (ev_aff0 P env q (c.u : ℚ) 0)
      (score_scale_one P env q _ _ _ (hres c.κ))
  let BV : Fin 4 → Score := ![scV (betaPlusSC 0), scV (betaPlusSC 1), scV (betaPlusSC 2),
    Pq.scale (1 / 2)]
  have hB : ∀ j : Fin 4, scoreSeries P env q (betaBoundE S j) = some (onePiece q (BV j)) := by
    intro j
    fin_cases j
    · exact hSC _
    · exact hSC _
    · exact hSC _
    · exact ev_aff0 P env q (1 / 2) (1 / 2)
  have hBS : ∀ j : Fin 4, scoreSeries P env q (GExpr.scale (A.boundWeight j : ℚ) (betaBoundE S j)) =
      some (onePiece q ((BV j).scale (A.boundWeight j : ℚ))) :=
    fun j => score_scale_one P env q _ _ _ (hB j)
  unfold betaAtomExpr
  rw [betaSumE_plain P env q hq _
    ((Pq.scale (A.constant : ℚ)) ::
        (List.ofFn fun i : Fin 5 => ((E (i.val + 1)).add ((E i.val).scale (-1))).scale
          (A.lengthWeight i : ℚ)) ++
      (List.ofFn fun j : Fin 4 => (BV j).scale (A.boundWeight j : ℚ)))
    (forall₂_append'
      (List.Forall₂.cons (ev_aff0 P env q (A.constant : ℚ) 0)
        (forall₂_ofFn (fun e v => scoreSeries P env q e = some (onePiece q v))
          (fun i : Fin 5 => GExpr.scale (A.lengthWeight i : ℚ) (betaLenE S π i))
          (fun i : Fin 5 => ((E (i.val + 1)).add ((E i.val).scale (-1))).scale
            (A.lengthWeight i : ℚ)) hLenS))
      (forall₂_ofFn (fun e v => scoreSeries P env q e = some (onePiece q v))
        (fun j : Fin 4 => GExpr.scale (A.boundWeight j : ℚ) (betaBoundE S j))
        (fun j : Fin 4 => (BV j).scale (A.boundWeight j : ℚ)) hBS))]
  congr 2
  apply Score.ext_cd
  intro i
  have hE0 : E 0 = Score.zero := by simp [E]
  have hE1 : E 1 = Rl.getD (π[0]?.getD 0).val Score.zero := by simp [E]
  have hE2 : E 2 = Rl.getD (π[1]?.getD 0).val Score.zero := by simp [E]
  have hE3 : E 3 = Rl.getD (π[2]?.getD 0).val Score.zero := by simp [E]
  have hE4 : E 4 = Rl.getD (π[3]?.getD 0).val Score.zero := by simp [E]
  have hE5 : E 5 = Pq.scale 1 := by simp [E]
  have hBV0 : BV 0 = (Pq.scale ((0 : ℤ) : ℚ)).add ((r4).scale ((1 : ℤ) : ℚ)) := rfl
  have hBV1 : BV 1 = (Pq.scale ((1 : ℤ) : ℚ)).add ((r6).scale ((-1 : ℤ) : ℚ)) := rfl
  have hBV2 : BV 2 = (Pq.scale ((1 : ℤ) : ℚ)).add ((r5).scale ((-1 : ℤ) : ℚ)) := rfl
  have hBV3 : BV 3 = Pq.scale (1 / 2) := rfl
  have hsel : ∀ (c : Fin 4) (y : ℚ), y * Score.cd i ([r0, r1, r2, r3, r4, r5, r6].getD c.val Score.zero) =
      (if c.val = 0 then y else 0) * Score.cd i r0 + (if c.val = 1 then y else 0) * Score.cd i r1 +
      (if c.val = 2 then y else 0) * Score.cd i r2 + (if c.val = 3 then y else 0) * Score.cd i r3 := by
    intro c y
    fin_cases c <;> simp
  simp only [hRl, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, List.cons_append,
    List.nil_append, scDotQ, atomWeights, Score.cd_add, Score.cd_scale, Score.cd_zero,
    Fin.val_succ, Fin.val_zero, Nat.reduceAdd, zero_add, hE0, hE1, hE2, hE3, hE4, hE5,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, Fin.isValue, hBV0, hBV1, hBV2, hBV3]
  push_cast
  linear_combination (hsel (π[0]?.getD 0) ((A.lengthWeight 0 : ℚ) - A.lengthWeight 1)) +
    (hsel (π[1]?.getD 0) ((A.lengthWeight 1 : ℚ) - A.lengthWeight 2)) +
    (hsel (π[2]?.getD 0) ((A.lengthWeight 2 : ℚ) - A.lengthWeight 3)) +
    (hsel (π[3]?.getD 0) ((A.lengthWeight 3 : ℚ) - A.lengthWeight 4))

end atom

end CatalanCore.Uniform.Content.Generic.UR
