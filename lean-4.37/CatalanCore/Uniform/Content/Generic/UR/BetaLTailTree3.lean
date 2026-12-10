module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLTailTree2

/-! # Beta lookup tail, `tree_rel`

The lookup's tree branch, when it returns a series, is the plain image of the plain compile of the type tree.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.BetaLHead

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
  CatalanCore.Uniform.Content.Generic.HOL
open CatalanCore.Uniform.Content.Generic.UR.IntEval (Pt)
open CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail

theorem adjD_of_adjDistinct (i : ℕ) : ∀ l : ISer (List Bool), adjDistinct i l = true →
    AdjD (typeOf i) (ser id l)
  | [], _ => trivial
  | [a], _ => trivial
  | a :: b :: rest, h => by
    simp only [adjDistinct, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact ⟨h.1, adjD_of_adjDistinct i (b :: rest) (by simpa [adjDistinct] using h.2)⟩

theorem getD_map_toScore {D : ℕ} (rv : List Sc) (n : ℕ) :
    (rv.map (Sc.toScore D)).getD n TailCompiler.Score.zero = (rv.getD n Sc.zero).toScore D := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : rv[n]? <;> simp [Sc.toScore_zero]

theorem getD_tabs_cut {α β : Type} (F : List α → List β) (cg pg : List (List α)) (hF : F [] = [])
    (idx : ℕ) (h : idx < cg.length) :
    ((cg ++ pg).map F).getD idx [] = F (cg.getD idx []) := by
  have h2 : idx < (cg.map F).length := by simpa using h
  simp only [List.getD_eq_getElem?_getD, List.map_append]
  rw [List.getElem?_append_left h2, List.getElem?_map]
  cases hh : cg[idx]? <;> simp [hF]

theorem getD_tabs_plus {α β : Type} (F : List α → List β) (cg pg : List (List α)) (hF : F [] = [])
    (idx : ℕ) (hcg : cg.length = 12) :
    ((cg ++ pg).map F).getD (12 + idx) [] = F (pg.getD idx []) := by
  simp only [List.getD_eq_getElem?_getD, List.map_append]
  rw [List.getElem?_append_right (by simp [hcg])]
  simp only [List.length_map, hcg, Nat.add_sub_cancel_left, List.getElem?_map]
  cases hh : pg[idx]? <;> simp [hF]


theorem tree_rel {D : ℕ} (hD : 0 < D) (P : ℕ) (S : BetaScheme) (env : List IP) (w : ISpan)
    (hw : w.Ok) (hlt : w.toSpan.lower < w.toSpan.upper) :
    RelS D (treeLookupT betaAIface S D P env w)
      (TailCompiler.scoreSeries (P : ℚ) (env.map (IP.toPoly 1)) w.toSpan
        (betaTypeTree S fun d π σ => betaGainExprB0 S d π σ)) := by
  intro xs h
  unfold treeLookupT at h
  split at h
  swap
  · simp at h
  next dimf cg pg rv hdim hcg hpg hrv =>
  split at h
  · simp at h
  next i hfi =>
  dsimp only at h
  split at h
  swap
  · simp at h
  next hc =>
  have hev : D % 2 = 0 := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1
  have hadj : adjDistinct i (combineSer w (cg ++ pg)) = true := by
    simp only [Bool.and_eq_true] at hc; exact hc.2
  have hdl : dimf.length = 7 := by
    have := optList_length _ _ _ hdim; simpa [betaDims] using this
  have hcgl : cg.length = 12 := by
    have := optList_length _ _ _ hcg; simpa [cutPairs] using this
  have hpgl : pg.length = 6 := by
    have := optList_length _ _ _ hpg; simpa [plusPairs] using this
  have hrvl : rv.length = 7 := by
    have := optList_length _ _ _ hrv; simpa using this
  have hi7 : i < 7 := by have := firstIdx_lt _ _ _ hfi; omega
  have hxs := h
  -- the tables
  have hcutS : ∀ idx, idx < 12 → SerOk (cg.getD idx []) ∧ TailCompiler.guardSeries (P : ℚ)
      (env.map (IP.toPoly 1)) w.toSpan
      (cutGuardAt S (cutPairs.getD idx (0, 0)).1 (cutPairs.getD idx (0, 0)).2) =
        some (ser id (cg.getD idx [])) := by
    intro idx hidx
    have := optList_getD (fun ab : Fin 4 × Fin 4 => guardSeries D P env w (cutGuardAt S ab.1 ab.2))
      (0, 0) [] cutPairs cg hcg idx (by simpa [cutPairs] using hidx)
    exact guardSeries_eq hD P _ env w hw _ this
  have hplusS : ∀ idx, idx < 6 → SerOk (pg.getD idx []) ∧ TailCompiler.guardSeries (P : ℚ)
      (env.map (IP.toPoly 1)) w.toSpan
      (plusGuardAt S (plusPairs.getD idx (0, 0)).1 (plusPairs.getD idx (0, 0)).2) =
        some (ser id (pg.getD idx [])) := by
    intro idx hidx
    have := optList_getD (fun ab : Fin 3 × Fin 3 => guardSeries D P env w (plusGuardAt S ab.1 ab.2))
      (0, 0) [] plusPairs pg hpg idx (by simpa [plusPairs] using hidx)
    exact guardSeries_eq hD P _ env w hw _ this
  have hallC : ∀ s ∈ cg ++ pg, SerOk s ∧ TailCompiler.Cov w.toSpan.lower w.toSpan.upper (ser id s) := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨ab, _, hab⟩ := optList_mem _ _ _ hcg s hs
      obtain ⟨o, e⟩ := guardSeries_eq hD P _ env w hw s hab
      exact ⟨o, table_cov _ _ _ _ w.toSpan hlt _ e⟩
    · obtain ⟨ab, _, hab⟩ := optList_mem _ _ _ hpg s hs
      obtain ⟨o, e⟩ := guardSeries_eq hD P _ env w hw s hab
      exact ⟨o, table_cov _ _ _ _ w.toSpan hlt _ e⟩
  obtain ⟨hcs, hcc, hcsat⟩ := combine_spec w hw hlt (cg ++ pg) hallC
  -- the refinement
  obtain ⟨o2, e2⟩ := refinePieces_ser id (Sc.toScore D)
    (fun w' (fl : List Bool) =>
      match typeOf i fl with
      | some (i, j, k) =>
        envelopeT P w' ((betaAIface.weightAt i j k).map fun z =>
          dotS z (⟨IP.zero, ⟨D, 0, 0⟩⟩ :: ⟨IP.zero, ⟨D / 2, 0, 0⟩⟩ :: rv))
      | none => none)
    (leafP (P : ℚ) i (rv.map (Sc.toScore D)))
    (fun w' fl r hw' hr => leaf_rel hD hev P i hi7 rv w' hw' fl r hr)
    (combineSer w (cg ++ pg)) hcs xs hxs
  let Wd : Wld S (P : ℚ) (env.map (IP.toPoly 1)) w.toSpan :=
    { i := i
      hi := hi7
      dimf := dimf
      rvQ := rv.map (Sc.toScore D)
      cells := ser id (combineSer w (cg ++ pg))
      tabs := (cg ++ pg).map (ser id)
      ysL := ser (Sc.toScore D) xs
      u_lt := hlt
      dimf_len := hdl
      rvQ_len := by simpa using hrvl
      tabs_len := by simp [hcgl, hpgl]
      fi := hfi
      dim := fun m hm => by
        have := optList_getD (fun d => singleOn w (guardSeries D P env w (betaDimGuard S d))) 0 false
          betaDims dimf hdim m (by simpa [betaDims] using hm)
        exact singleOn_guard hD P env w hw _ _ this
      res := fun κ => by
        have := optList_getD (fun k : Fin 7 => singleOn w (residueSeries D P env w (betaForm S k)))
          (0 : Fin 7) Sc.zero [0, 1, 2, 3, 4, 5, 6] rv hrv κ.val (by simp)
        have hκ : ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).getD κ.val 0 = κ := by
          fin_cases κ <;> rfl
        rw [hκ] at this
        have := singleOn_residue hD P env w hw _ _ this
        rw [this, getD_map_toScore]
      cutT := fun idx hidx => by
        rw [getD_tabs_cut (ser id) cg pg rfl idx (by omega)]
        exact (hcutS idx hidx).2
      plusT := fun idx hidx => by
        rw [getD_tabs_plus (ser id) cg pg rfl idx hcgl]
        exact (hplusS idx hidx).2
      tabcov := fun idx hidx => by
        by_cases h12 : idx < 12
        · rw [getD_tabs_cut (ser id) cg pg rfl idx (by omega)]
          exact table_cov _ _ _ _ w.toSpan hlt _ (hcutS idx h12).2
        · have : idx = 12 + (idx - 12) := by omega
          rw [this, getD_tabs_plus (ser id) cg pg rfl (idx - 12) hcgl]
          exact table_cov _ _ _ _ w.toSpan hlt _ (hplusS (idx - 12) (by omega)).2
      cov := hcc
      csat := fun t t1 t2 => by
        rw [hcsat t t1 t2, optL_eq_optList, List.map_map]
        rfl
      adj := adjD_of_adjDistinct i _ hadj
      ref := e2 }
  refine ⟨o2, ?_⟩
  exact Wd.tree

end CatalanCore.Uniform.Content.Generic.UR.BetaLHead
