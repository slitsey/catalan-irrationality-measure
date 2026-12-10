module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLTailSem
public import CatalanCore.Uniform.Content.Generic.UR.BetaLTailSel
public import CatalanCore.Uniform.Content.Generic.UR.BetaLTailTab
public import CatalanCore.Uniform.Content.Generic.UR.BetaLTailLeaf

/-! # Beta lookup tail, the tree branch is the plain tree

`tree_rel`: whenever `treeLookupT` returns a series, the plain compile of the type tree returns its plain
image.  The cells of the overlay of the comparison tables are exactly the chain-true regions of the
plain walk (`cell_of_window`: adjacent cells have distinct types), so the leaves agree window by window.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.BetaLHead

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
  CatalanCore.Uniform.Content.Generic.HOL
open CatalanCore.Uniform.Content.Generic.UR.IntEval (Pt)

/-! ### chains of flags -/

theorem chainFlag_congr {α : Type} (f f' : α → α → Bool) (tru : Bool) :
    ∀ (π : List α), (∀ a b pre post, π = pre ++ a :: b :: post → f a b = f' a b) →
      chainFlag f tru π = chainFlag f' tru π
  | [], _ => rfl
  | [a], _ => rfl
  | a :: b :: rest, h => by
    simp only [chainFlag]
    rw [h a b [] rest rfl, chainFlag_congr f f' tru (b :: rest)
      (fun a' b' pre post hp => h a' b' (a :: pre) post (by simp [hp]))]

/-- At a point where the pair tables read the flags, the chain value is the chain flag. -/
theorem chainVal_flag {α : Type} (pv : α → α → ℚ → Option Bool) (fl : α → α → Bool) (t : ℚ) :
    ∀ (π : List α), (∀ a b pre post, π = pre ++ a :: b :: post → pv a b t = some (fl a b)) →
      chainVal pv π t = some (chainFlag fl true π)
  | [], _ => rfl
  | [a], _ => rfl
  | a :: b :: rest, h => by
    have h1 := h a b [] rest rfl
    have h2 := chainVal_flag pv fl t (b :: rest)
      (fun a' b' pre post hp => h a' b' (a :: pre) post (by simp [hp]))
    simp only [chainVal, chainFlag, h1, h2]

/-- A chain value that is `none` has an adjacent pair whose table value is `none`. -/
theorem chainVal_none {α : Type} (pv : α → α → ℚ → Option Bool) (t : ℚ) :
    ∀ (π : List α), chainVal pv π t = none → ∃ a b pre post, π = pre ++ a :: b :: post ∧ pv a b t = none
  | [], h => by simp [chainVal] at h
  | [a], h => by simp [chainVal] at h
  | a :: b :: rest, h => by
    simp only [chainVal] at h
    cases h1 : pv a b t with
    | none => exact ⟨a, b, [], rest, rfl, h1⟩
    | some x =>
      cases h2 : chainVal pv (b :: rest) t with
      | none =>
        obtain ⟨a', b', pre, post, hp, hn⟩ := chainVal_none pv t (b :: rest) h2
        exact ⟨a', b', a :: pre, post, by simp [hp], hn⟩
      | some y => simp [h1, h2] at h


open CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail

theorem table_cov (P : ℚ) (env : List TailCompiler.Poly) (a : Affine) (strict : Bool) (u : TailCompiler.Span)
    (hu : u.lower < u.upper) (Tab : TailCompiler.Series Bool)
    (h : TailCompiler.guardSeries P env u (.affine a strict) = some Tab) :
    TailCompiler.Cov u.lower u.upper Tab := by
  obtain ⟨G, hG, hc, _⟩ := table_restrict P env a strict u u hu le_rfl le_rfl Tab h
  rw [h] at hG
  cases hG
  exact hc

/-- The plain leaf of a cell, read from the cell's flags. -/
def leafP (P : ℚ) (i : ℕ) (rvQ : List TailCompiler.Score) (sp : TailCompiler.Span) (fl : List Bool) :
    Option (TailCompiler.Series TailCompiler.Score) :=
  match typeOf i fl with
  | some (i', j, k) =>
    TailCompiler.envelopeP P sp
      ((betaB0Atoms (betaDims.getD i' 0) (betaCutOrders.getD j []) (betaPlusOrders.getD k [])).map
        fun A => scDotQ (atomWeights (betaCutOrders.getD j []) A)
          (Pq :: Pq.scale (1 / 2) :: rvQ))
  | none => none

theorem typeOf_spec (i : ℕ) (fl : List Bool) (i' j k : ℕ) (h : typeOf i fl = some (i', j, k)) :
    i' = i ∧ j < 24 ∧ k < 6 := by
  unfold typeOf at h
  dsimp only at h
  split at h
  next j0 k0 hj hk =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨e1, e2, e3⟩ := h
    subst e1; subst e2; subst e3
    have a1 := firstIdx_lt _ _ _ hj
    have a2 := firstIdx_lt _ _ _ hk
    exact ⟨rfl, by simpa [betaCutOrders] using a1, by simpa [betaPlusOrders] using a2⟩
  next => simp at h

theorem leaf_rel {D : ℕ} (hD : 0 < D) (hev : D % 2 = 0) (P : ℕ) (i : ℕ) (hi : i < 7) (rv : List Sc)
    (w' : ISpan) (hw' : w'.Ok) (fl : List Bool) (r : ISer Sc)
    (h : (match typeOf i fl with
      | some (i, j, k) =>
        envelopeT P w' ((betaAIface.weightAt i j k).map fun z =>
          dotS z (⟨IP.zero, ⟨D, 0, 0⟩⟩ :: ⟨IP.zero, ⟨D / 2, 0, 0⟩⟩ :: rv))
      | none => none) = some r) :
    SerOk r ∧ leafP (P : ℚ) i (rv.map (Sc.toScore D)) w'.toSpan fl = some (ser (Sc.toScore D) r) := by
  unfold leafP
  cases ht : typeOf i fl with
  | none => simp [ht] at h
  | some t =>
    obtain ⟨i', j, k⟩ := t
    obtain ⟨hij, hj, hk⟩ := typeOf_spec i fl i' j k ht
    subst hij
    simp only [ht] at h ⊢
    obtain ⟨o, e⟩ := envelopeT_rel hD P w' hw' _ r h
    refine ⟨o, ?_⟩
    have hwa : betaAIface.weightAt i' j k = (betaB0Atoms (betaDims.getD i' 0) (betaCutOrders.getD j [])
        (betaPlusOrders.getD k [])).map (atomWeights (betaCutOrders.getD j [])) :=
      betaWeightAt_eq i' j k hi hj hk
    rw [hwa] at e
    simp only [List.map_map] at e
    have hl : ((betaB0Atoms (betaDims.getD i' 0) (betaCutOrders.getD j []) (betaPlusOrders.getD k [])).map
        fun A => scDotQ (atomWeights (betaCutOrders.getD j []) A) (Pq :: Pq.scale (1 / 2) :: rv.map (Sc.toScore D)))
        = List.map ((Sc.toScore D) ∘ (fun z => dotS z (⟨IP.zero, ⟨D, 0, 0⟩⟩ :: ⟨IP.zero, ⟨D / 2, 0, 0⟩⟩ :: rv)) ∘
            atomWeights (betaCutOrders.getD j []))
          (betaB0Atoms (betaDims.getD i' 0) (betaCutOrders.getD j []) (betaPlusOrders.getD k [])) := by
      apply List.map_congr_left
      intro A _
      simp only [Function.comp]
      rw [toScore_dotS hD, toScore_basis hD hev]
    rw [hl]
    exact e


/-! ### the plain world of one tree window -/

structure Wld (S : BetaScheme) (P : ℚ) (env : List TailCompiler.Poly) (u : TailCompiler.Span) where
  i : ℕ
  hi : i < 7
  dimf : List Bool
  rvQ : List TailCompiler.Score
  cells : TailCompiler.Series (List Bool)
  tabs : List (TailCompiler.Series Bool)
  ysL : TailCompiler.Series TailCompiler.Score
  u_lt : u.lower < u.upper
  dimf_len : dimf.length = 7
  rvQ_len : rvQ.length = 7
  tabs_len : tabs.length = 18
  fi : firstIdx (fun b => b) dimf = some i
  dim : ∀ m, m < 7 → TailCompiler.guardSeries P env u (betaDimGuard S (betaDims.getD m 0)) =
    some [⟨u, dimf.getD m false⟩]
  res : ∀ κ : Fin 7, TailCompiler.residueSeries P env u (betaForm S κ) =
    some [⟨u, rvQ.getD κ.val TailCompiler.Score.zero⟩]
  cutT : ∀ idx, idx < 12 → TailCompiler.guardSeries P env u
    (cutGuardAt S (cutPairs.getD idx (0, 0)).1 (cutPairs.getD idx (0, 0)).2) = some (tabs.getD idx [])
  plusT : ∀ idx, idx < 6 → TailCompiler.guardSeries P env u
    (plusGuardAt S (plusPairs.getD idx (0, 0)).1 (plusPairs.getD idx (0, 0)).2) =
      some (tabs.getD (12 + idx) [])
  tabcov : ∀ idx, idx < 18 → TailCompiler.Cov u.lower u.upper (tabs.getD idx [])
  cov : TailCompiler.Cov u.lower u.upper cells
  csat : ∀ t, u.lower < t → t < u.upper →
    TailCompiler.sat cells t = optList (tabs.map fun s => TailCompiler.sat s t)
  adj : AdjD (typeOf i) cells
  ref : TailCompiler.refinePieces (leafP P i rvQ) cells = some ysL

section wld

variable {S : BetaScheme} {P : ℚ} {env : List TailCompiler.Poly} {u : TailCompiler.Span}
  (W : Wld S P env u)

theorem Wld.flags (t : ℚ) (t1 : u.lower < t) (t2 : t < u.upper) (fl : List Bool)
    (h : TailCompiler.sat W.cells t = some fl) :
    ∀ idx, idx < 18 → TailCompiler.sat (W.tabs.getD idx []) t = some (fl.getD idx false) := by
  rw [W.csat t t1 t2] at h
  intro idx hidx
  have := optList_getD (fun s => TailCompiler.sat s t) [] false W.tabs fl h idx (by rw [W.tabs_len]; omega)
  exact this

theorem Wld.irreg (t : ℚ) (t1 : u.lower < t) (t2 : t < u.upper) (idx : ℕ) (hidx : idx < 18)
    (hn : TailCompiler.sat (W.tabs.getD idx []) t = none) : TailCompiler.sat W.cells t = none := by
  by_contra hne
  obtain ⟨fl, hfl⟩ := Option.ne_none_iff_exists'.mp hne
  have := W.flags t t1 t2 fl hfl idx hidx
  rw [hn] at this; simp at this

theorem Wld.reg_exists (a b : ℚ) (hab : a < b) (ha : u.lower ≤ a) (hb : b ≤ u.upper) :
    ∃ t, a < t ∧ t < b ∧ ∃ fl, TailCompiler.sat W.cells t = some fl := by
  have hinf := Set.Ioo_infinite hab
  obtain ⟨t, ht, hnot⟩ := hinf.exists_notMem_finset (W.cells.map (fun p => p.span.upper)).toFinset
  refine ⟨t, ht.1, ht.2, ?_⟩
  have hne : ∀ x ∈ W.cells, t ≠ x.span.upper := by
    intro x hx he
    apply hnot
    rw [he]
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨x, hx, rfl⟩
  obtain ⟨x, hx, _, _, hs⟩ := TailCompiler.sat_find W.cov t (by linarith [ht.1]) (by linarith [ht.2]) hne
  exact ⟨x.value, hs⟩

theorem Wld.rules : TailCompiler.Cov u.lower u.upper W.ysL ∧
    (∀ c ∈ W.cells, ∃ r, leafP P W.i W.rvQ c.span c.value = some r ∧
      TailCompiler.Cov c.span.lower c.span.upper r) ∧
    (∀ c ∈ W.cells, ∀ r, leafP P W.i W.rvQ c.span c.value = some r →
      ∀ t, c.span.lower < t → t < c.span.upper → TailCompiler.sat W.ysL t = TailCompiler.sat r t) ∧
    (∀ t, u.lower < t → t < u.upper → TailCompiler.sat W.cells t = none →
      TailCompiler.sat W.ysL t = none) := by
  have hex : ∀ c ∈ W.cells, ∃ r, leafP P W.i W.rvQ c.span c.value = some r ∧
      TailCompiler.Cov c.span.lower c.span.upper r := by
    intro c hc
    obtain ⟨r, hr⟩ := TailCompiler.refine_inv _ _ _ W.ref c hc
    refine ⟨r, hr, ?_⟩
    unfold leafP at hr
    cases ht : typeOf W.i c.value with
    | none => simp [ht] at hr
    | some t =>
      obtain ⟨i', j, k⟩ := t
      simp only [ht] at hr
      exact TailCompiler.envelopeP_cov _ _ (TailCompiler.cov_lt W.cov c hc) _ _ hr
  obtain ⟨ys, hys, hc, hp, hb⟩ := TailCompiler.refine_spec (leafP P W.i W.rvQ) W.cells u.lower u.upper
    W.cov hex
  rw [W.ref] at hys
  cases hys
  exact ⟨hc, hex, hp, hb⟩

end wld

end CatalanCore.Uniform.Content.Generic.UR.BetaLHead
