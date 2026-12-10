module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLTail
public import CatalanCore.Uniform.Content.Generic.UR.BetaLTailAtom

/-! # Beta lookup tail, the leaf

`leaf_plain`: the plain series of the gain leaf on a window where the residues are single pieces is
`envelopeP` of the atom scores.  `envelopeT_rel`: the integer envelope is the plain one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric TailCompiler
open CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail (IP ISpan IPc ISer Sc SerOk ser mapPieces)
open CatalanCore.Uniform.Content.Generic.UR.BetaLHead

section leaf

variable (S : BetaScheme) (P : ℚ) (env : List Poly) (q : Span) (r0 r1 r2 r3 r4 r5 r6 : Score)

theorem forall₂_map_of {α β γ : Type} (R : β → γ → Prop) (f : α → β) (g : α → γ) :
    ∀ (L : List α), (∀ a ∈ L, R (f a) (g a)) → List.Forall₂ R (L.map f) (L.map g)
  | [], _ => List.Forall₂.nil
  | a :: as, h => List.Forall₂.cons (h a List.mem_cons_self)
      (forall₂_map_of R f g as (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem leaf_plain (hq : q.lower < q.upper)
    (hres : ∀ κ : Fin 7, residueSeries P env q (betaForm S κ) =
      some [⟨q, ([r0, r1, r2, r3, r4, r5, r6] : List Score).getD κ.val Score.zero⟩])
    (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) :
    scoreSeries P env q (betaGainExprB0 S d π σ) =
      envelopeP P q ((betaB0Atoms d π σ).map fun A => scDotQ (atomWeights π A)
        [Pq, Pq.scale (1 / 2), r0, r1, r2, r3, r4, r5, r6]) := by
  unfold betaGainExprB0 betaB0Atoms
  set Dg := betaB0Sig d π σ
  have hfold : (betaB0Idx Dg).foldr (fun a acc => GExpr.max (betaAtomExpr S π (betaB0Atom Dg a)) acc)
      betaZeroE = ((betaB0Idx Dg).map fun a => betaAtomExpr S π (betaB0Atom Dg a)).foldr
        (fun e acc => GExpr.max e acc) betaZeroE := by
    rw [List.foldr_map]
  rw [hfold]
  have h2 : List.Forall₂ (fun e v => scoreSeries P env q e = some (onePiece q v))
      ((betaB0Idx Dg).map fun a => betaAtomExpr S π (betaB0Atom Dg a))
      ((betaB0Idx Dg).map fun a => scDotQ (atomWeights π (betaB0Atom Dg a))
        [Pq, Pq.scale (1 / 2), r0, r1, r2, r3, r4, r5, r6]) :=
    forall₂_map_of _ _ _ _ (fun a _ => atom_plain S P env q r0 r1 r2 r3 r4 r5 r6 hq hres π _)
  rw [score_max_fold P env q betaZeroE (ev_zeroE P env q) _ _ h2, List.map_map]
  rfl

end leaf

/-! ### the integer envelope is the plain one, and the basis -/

section toscore

open CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail

theorem toScore_scSmul {D : ℕ} (hD : 0 < D) (z : ℤ) (x : Sc) :
    (scSmul z x).toScore D = (x.toScore D).scale (z : ℚ) := by
  simp only [scSmul, Sc.toScore, IP.toPoly_eq, TailCompiler.Score.scale, TailCompiler.Poly.scale]
  push_cast
  simp only [TailCompiler.Score.mk.injEq, TailCompiler.Poly.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> ring

theorem toScore_dotS {D : ℕ} (hD : 0 < D) :
    ∀ (W : List ℤ) (B : List Sc), (dotS W B).toScore D = scDotQ W (B.map (Sc.toScore D))
  | z :: zs, s :: ss => by
    simp only [dotS, scDotQ, List.map_cons, Sc.toScore_add, toScore_scSmul hD,
      toScore_dotS hD zs ss]
  | [], _ => by simp [dotS, scDotQ, Sc.toScore_zero]
  | _ :: _, [] => by simp [dotS, scDotQ, Sc.toScore_zero]

theorem toScore_basis {D : ℕ} (hD : 0 < D) (hev : D % 2 = 0) (rv : List Sc) :
    (⟨IP.zero, ⟨D, 0, 0⟩⟩ :: ⟨IP.zero, ⟨D / 2, 0, 0⟩⟩ :: rv : List Sc).map (Sc.toScore D) =
      Pq :: Pq.scale (1 / 2) :: rv.map (Sc.toScore D) := by
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨m, hm⟩ : ∃ m, D = 2 * m := ⟨D / 2, by omega⟩
  have hm' : (D / 2 : ℕ) = m := by omega
  simp only [List.map_cons, Sc.toScore, IP.toPoly_eq, IP.zero, Pq, TailCompiler.Score.scale,
    TailCompiler.Poly.scale, hm', List.cons.injEq, and_true]
  refine ⟨?_, ?_⟩
  · simp [hDq]
  · subst hm
    have hmq : (m : ℚ) ≠ 0 := by
      intro h; apply hDq; push_cast; rw [h]; ring
    push_cast
    simp [hmq]
    field_simp

theorem envelopeT_rel {D : ℕ} (hD : 0 < D) (P : ℕ) (w : ISpan) (hw : w.Ok) :
    ∀ (atoms : List Sc) (r : ISer Sc), envelopeT P w atoms = some r →
      SerOk r ∧ envelopeP (P : ℚ) w.toSpan (atoms.map (Sc.toScore D)) = some (ser (Sc.toScore D) r)
  | [], r, h => by
    simp only [envelopeT, List.foldr_nil, Option.some.injEq] at h
    subst h
    refine ⟨onePiece_ok _ _ hw, ?_⟩
    simp [envelopeP, onePiece_ser, Sc.toScore_zero]
  | a :: as, r, h => by
    have hfold : envelopeT P w (a :: as) = (do
        let ys ← envelopeT P w as
        refinePieces (fun w2 (p : Sc × Sc) => chooseExtreme P w2 true p.1 p.2)
          (IntEval.Tail.overlay (onePiece w a) ys)) := by
      simp only [envelopeT, List.foldr_cons]
    rw [hfold] at h
    cases h1 : envelopeT P w as with
    | none => simp [h1, bind, Option.bind] at h
    | some ys =>
      simp only [h1, bind, Option.bind] at h
      obtain ⟨o1, e1⟩ := envelopeT_rel hD P w hw as ys h1
      obtain ⟨ov1, ov2⟩ := overlay_ser (Sc.toScore D) (Sc.toScore D) (onePiece w a) ys
        (onePiece_ok _ _ hw) o1
      obtain ⟨r1, r2⟩ := refinePieces_ser (Prod.map (Sc.toScore D) (Sc.toScore D)) (Sc.toScore D)
        (fun w2 (p : Sc × Sc) => chooseExtreme P w2 true p.1 p.2)
        (fun w2 (p : TailCompiler.Score × TailCompiler.Score) =>
          TailCompiler.chooseExtreme (P : ℚ) w2 true p.1 p.2)
        (fun w2 p r hw2 hr => chooseExtreme_eq hD P hw2 true p.1 p.2 hr)
        _ ov1 r h
      refine ⟨r1, ?_⟩
      simp only [List.map_cons, envelopeP, e1, bind, Option.bind]
      rw [onePiece_ser (Sc.toScore D) w a] at ov2
      rw [ov2] at r2
      exact r2

end toscore

end CatalanCore.Uniform.Content.Generic.UR
