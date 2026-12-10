module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLHeadSel

/-! # Beta lookup head, BH3: the pieces of a declined window

A window `[lo, hi]` of the Beta body has a table of 19 guard run lists (12 cut comparisons, 6 plus
comparisons, the true guard).  Cut the window at the sorted run endpoints of the table: on each
piece every guard is constant, the flags are READ from the table (no guard is re-evaluated), the
type `(d, π, σ)` is selected, and the piece is compiled from the part A basis/weight facts.  Every
statement here is proved against `GExpr.contAt` (semantic validity), not against the run list of
`compileAtI`, because the pieces cut the window in other places than the plain compiler.

Part A's facts enter through `BetaAIface`, whose fields are the exact signatures of part A's
definitions and theorems (BETA-LOOKUP-A-NOTES, "EXACT STATEMENTS"); when part A is built the
interface is instantiated by it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.BetaLHead

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
  CatalanCore.Uniform.Content.Generic.UR.IntEval
open CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile (Run)
open CatalanCore.Uniform.Content.Generic.HOL

/-- Part A, as hypotheses (exact signatures of its statements). -/
structure BetaAIface where
  floors : BetaScheme → List ℤ → Pt → Pt → Option (List ℤ)
  basisFrom : BetaScheme → ℕ → List ℤ → List ℤ → Option (List F)
  dotF : List ℤ → List F → F
  weightAt : ℕ → ℕ → ℕ → List (List ℤ)
  envelope : Pt → Pt → List F → List (R F)
  dimInt : List ℤ → ℤ
  dimFlag : ℤ → ℕ → Bool
  /-- `betaDimGuard_const` -/
  dimGuard_const : ∀ (S : BetaScheme) (env : List ℤ) (lo hi : Pt), lo.lt hi = true →
    ∀ fl, floors S env lo hi = some fl → ∀ d : ℕ,
      guardRunsI env lo hi (betaDimGuard S d) = [⟨lo, hi, dimFlag (dimInt fl) d⟩]
  /-- `betaGainB0_env_wts` with `betaWeightAt_eq` and `betaBasis_ok`. -/
  leaf_eq : ∀ (S : BetaScheme) (D : ℕ) (env : List ℤ) (lo hi : Pt), lo.lt hi = true →
    ∀ (fl : List ℤ) (b : List F), floors S env lo hi = some fl → basisFrom S D env fl = some b →
    ∀ i j k : ℕ, i < 7 → j < 24 → k < 6 →
      compileAtI D env lo hi (betaGainExprB0 S (betaDims.getD i 0) (betaCutOrders.getD j [])
        (betaPlusOrders.getD k [])) =
        some (envelope lo hi ((weightAt i j k).map fun w => dotF w b))

/-! ### The guard table -/

def cutPairs : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2)]

def plusPairs : List (Fin 3 × Fin 3) := [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]

def pairIdx4 (a b : Fin 4) : ℕ := a.val * 3 + (if b.val < a.val then b.val else b.val - 1)
def pairIdx3 (a b : Fin 3) : ℕ := a.val * 2 + (if b.val < a.val then b.val else b.val - 1)

def cutGuardAt (S : BetaScheme) (a b : Fin 4) : Guard :=
  betaCmp S (betaCutSC a) (betaCutSC b) (decide (¬ a ≤ b))
def plusGuardAt (S : BetaScheme) (a b : Fin 3) : Guard :=
  betaCmp S (betaPlusSC a) (betaPlusSC b) (decide (¬ a ≤ b))

theorem betaCutGuard_eq (S : BetaScheme) (π : List (Fin 4)) :
    betaCutGuard S π = betaChainGuard (cutGuardAt S) π := rfl
theorem betaPlusGuard_eq (S : BetaScheme) (σ : List (Fin 3)) :
    betaPlusGuard S σ = betaChainGuard (plusGuardAt S) σ := rfl

/-- The table of a window. -/
def ctOf (S : BetaScheme) (env : List ℤ) (lo hi : Pt) : List (List (R Bool)) :=
  cutPairs.map fun ab => guardRunsI env lo hi (cutGuardAt S ab.1 ab.2)
def ptOf (S : BetaScheme) (env : List ℤ) (lo hi : Pt) : List (List (R Bool)) :=
  plusPairs.map fun ab => guardRunsI env lo hi (plusGuardAt S ab.1 ab.2)

/-- Every consecutive pair of the order is a table pair. -/
def adjOK4 : List (Fin 4) → Bool
  | a :: b :: rest =>
      (cutPairs.getD (pairIdx4 a b) (0, 0) == (a, b)) && decide (pairIdx4 a b < 12) && adjOK4 (b :: rest)
  | _ => true
def adjOK3 : List (Fin 3) → Bool
  | a :: b :: rest =>
      (plusPairs.getD (pairIdx3 a b) (0, 0) == (a, b)) && decide (pairIdx3 a b < 6) && adjOK3 (b :: rest)
  | _ => true

theorem adjOK4_orders : ∀ π ∈ betaCutOrders, adjOK4 π = true := by decide
theorem adjOK3_orders : ∀ σ ∈ betaPlusOrders, adjOK3 σ = true := by decide

theorem adjOK4_adj : ∀ (π : List (Fin 4)), adjOK4 π = true → ∀ (a b : Fin 4) (pre post : List (Fin 4)),
    π = pre ++ a :: b :: post →
      cutPairs.getD (pairIdx4 a b) (0, 0) = (a, b) ∧ pairIdx4 a b < 12
  | [], _, a, b, pre, post, h => by simp at h
  | [c], _, a, b, pre, post, h => by
    cases pre with
    | nil => simp at h
    | cons e pre' => cases pre' <;> simp at h
  | c :: d :: rest, hok, a, b, pre, post, h => by
    simp only [adjOK4, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, _⟩ := h
      exact ⟨hok.1.1, hok.1.2⟩
    | cons e pre' =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact adjOK4_adj (d :: rest) hok.2 a b pre' post h.2

theorem adjOK3_adj : ∀ (π : List (Fin 3)), adjOK3 π = true → ∀ (a b : Fin 3) (pre post : List (Fin 3)),
    π = pre ++ a :: b :: post →
      plusPairs.getD (pairIdx3 a b) (0, 0) = (a, b) ∧ pairIdx3 a b < 6
  | [], _, a, b, pre, post, h => by simp at h
  | [c], _, a, b, pre, post, h => by
    cases pre with
    | nil => simp at h
    | cons e pre' => cases pre' <;> simp at h
  | c :: d :: rest, hok, a, b, pre, post, h => by
    simp only [adjOK3, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, _⟩ := h
      exact ⟨hok.1.1, hok.1.2⟩
    | cons e pre' =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact adjOK3_adj (d :: rest) hok.2 a b pre' post h.2

/-! ### Reading a table at a piece -/

/-- The value of the table at the piece `(a, b)`: the run that contains it. -/
def readAt (rs : List (R Bool)) (a b : Pt) : Option Bool :=
  match rs.find? (fun r => r.lo.le a && b.le r.hi) with
  | some r => some r.val
  | none => none

theorem readAt_sound (env : List ℤ) (lo hi : Pt) (hl : lo.Ok) (hh : hi.Ok) (hpos : 0 < lo.toRat)
    (g : Guard) (a b : Pt) (ha : a.Ok) (hb : b.Ok) (v : Bool)
    (h : readAt (guardRunsI env lo hi g) a b = some v) :
    ∀ x : ℝ, (a.toRat : ℝ) < x → x < (b.toRat : ℝ) → (g.cont env x ↔ v = true) := by
  intro x hx1 hx2
  unfold readAt at h
  cases hf : (guardRunsI env lo hi g).find? (fun r => r.lo.le a && b.le r.hi) with
  | none => simp [hf] at h
  | some r =>
    simp only [hf, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    have hro := guardRunsI_ok env lo hi hl hh g r hmem
    simp only [Bool.and_eq_true] at hpred
    have h1 := (Pt.le_iff hro.1 ha).mp hpred.1
    have h2 := (Pt.le_iff hb hro.2).mp hpred.2
    have hact : r.toRun.Active x := ⟨lt_of_le_of_lt (by exact_mod_cast h1) hx1,
      lt_of_lt_of_le hx2 (by exact_mod_cast h2)⟩
    have hm : r.toRun ∈ GExpr.HeadCompile.guardRuns env lo.toRat hi.toRat g := by
      rw [← GExpr.HeadCompile.Kernel.guardRuns_eq, ← guardRunsI_toRun env lo hi hl hh g]
      exact List.mem_map.mpr ⟨r, hmem, rfl⟩
    have := GExpr.HeadCompile.guardRuns_sound env lo.toRat hi.toRat g hpos r.toRun hm x hact
    rw [← h]
    exact this.symm

theorem Pt.le_self (a : Pt) : a.le a = true := by simp [Pt.le]

/-- A guard that is one run on the window is constant on it. -/
theorem cont_of_single (env : List ℤ) (lo hi : Pt) (hl : lo.Ok) (hh : hi.Ok) (hpos : 0 < lo.toRat)
    (g : Guard) (v : Bool) (h : guardRunsI env lo hi g = [⟨lo, hi, v⟩]) :
    ∀ x : ℝ, (lo.toRat : ℝ) < x → x < (hi.toRat : ℝ) → (g.cont env x ↔ v = true) := by
  apply readAt_sound env lo hi hl hh hpos g lo hi hl hh v
  simp [readAt, h, Pt.le_self]

/-- Total read of a list of options. -/
def optList {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: xs => (optList xs).map (a :: ·)

theorem optList_getD {α β : Type} (f : α → Option β) (d : α) (e : β) :
    ∀ (L : List α) (ys : List β), optList (L.map f) = some ys →
      ∀ i, i < L.length → f (L.getD i d) = some (ys.getD i e)
  | [], ys, _, i, hi => by simp at hi
  | a :: as, ys, h, i, hi => by
    cases hf : f a with
    | none => simp [List.map_cons, hf, optList] at h
    | some v =>
      cases hr : optList (as.map f) with
      | none => simp [List.map_cons, hf, hr, optList] at h
      | some ys' =>
        simp only [List.map_cons, hf, hr, optList, Option.map_some, Option.some.injEq] at h
        subst h
        cases i with
        | zero => simpa using hf
        | succ i =>
          simp only [List.getD_cons_succ]
          exact optList_getD f d e as ys' hr i (by simpa using hi)

theorem getD_map_of_lt {α β : Type} (f : α → β) (L : List α) (i : ℕ) (hi : i < L.length)
    (d : α) (d' : β) : (L.map f).getD i d' = f (L.getD i d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]

/-- The flags of a piece, read from the table. -/
def pieceFlags (ct pt : List (List (R Bool))) (tt : List (R Bool)) (a b : Pt) :
    Option (Bool × List Bool × List Bool) :=
  match readAt tt a b, optList (ct.map fun rs => readAt rs a b),
      optList (pt.map fun rs => readAt rs a b) with
  | some tru, some cf, some pf => some (tru, cf, pf)
  | _, _, _ => none

/-- The selected type of a piece, as three indices. -/
def selIdx (I : BetaAIface) (dimI : ℤ) (tru : Bool) (cf pf : List Bool) : Option (ℕ × ℕ × ℕ) :=
  match firstIdx (fun d => I.dimFlag dimI d) betaDims,
      firstIdx (chainFlag (fun x y => cf.getD (pairIdx4 x y) false) tru) betaCutOrders,
      firstIdx (chainFlag (fun x y => pf.getD (pairIdx3 x y) false) tru) betaPlusOrders with
  | some i, some j, some k => some (i, j, k)
  | _, _, _ => none

/-- One piece `[a, b]` of a declined window: the compilation of `aff + tree` on it, by the table. -/
def pieceOut (I : BetaAIface) (S : BetaScheme) (D : ℕ) (env : List ℤ)
    (ct pt : List (List (R Bool))) (tt : List (R Bool)) (a b : Pt) : Option (List (R F)) :=
  match I.floors S env a b with
  | none => none
  | some fl =>
    match I.basisFrom S D env fl with
    | none => none
    | some basis =>
      match pieceFlags ct pt tt a b with
      | none => none
      | some (tru, cf, pf) =>
        match selIdx I (I.dimInt fl) tru cf pf with
        | none => none
        | some (i, j, k) =>
          match compileAtI D env a b (betaAff (-2 * S.n) 0 0) with
          | none => none
          | some x => some (overlay addF x (I.envelope a b ((I.weightAt i j k).map fun w => I.dotF w basis)))

theorem pieceFlags_some {ct pt : List (List (R Bool))} {tt : List (R Bool)} {a b : Pt}
    {tru : Bool} {cf pf : List Bool} (h : pieceFlags ct pt tt a b = some (tru, cf, pf)) :
    readAt tt a b = some tru ∧ optList (ct.map fun rs => readAt rs a b) = some cf ∧
      optList (pt.map fun rs => readAt rs a b) = some pf := by
  unfold pieceFlags at h
  split at h
  · rename_i t1 c1 p1 h1 h2 h3
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨h1, h2, h3⟩
  · simp at h

theorem selIdx_some {I : BetaAIface} {dimI : ℤ} {tru : Bool} {cf pf : List Bool} {i j k : ℕ}
    (h : selIdx I dimI tru cf pf = some (i, j, k)) :
    firstIdx (fun d => I.dimFlag dimI d) betaDims = some i ∧
    firstIdx (chainFlag (fun x y => cf.getD (pairIdx4 x y) false) tru) betaCutOrders = some j ∧
    firstIdx (chainFlag (fun x y => pf.getD (pairIdx3 x y) false) tru) betaPlusOrders = some k := by
  unfold selIdx at h
  split at h
  · rename_i i' j' k' h1 h2 h3
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨h1, h2, h3⟩
  · simp at h

theorem betaDims_length : betaDims.length = 7 := rfl
theorem betaCutOrders_length : betaCutOrders.length = 24 := rfl
theorem betaPlusOrders_length : betaPlusOrders.length = 6 := rfl
theorem cutPairs_length : cutPairs.length = 12 := rfl
theorem plusPairs_length : plusPairs.length = 6 := rfl

/-- The tree and the selected leaf agree on a piece (semantic selection from the table). -/
theorem tree_eq_leaf_on_piece (I : BetaAIface) (S : BetaScheme) (env : List ℤ)
    (lo hi : Pt) (hl : lo.Ok) (hh : hi.Ok) (hpos : 0 < lo.toRat) (a b : Pt) (ha : a.Ok) (hb : b.Ok)
    (hlt : a.lt b = true) (ha0 : 0 < a.toRat) (fl : List ℤ) (hfl : I.floors S env a b = some fl)
    {tru : Bool} {cf pf : List Bool}
    (hpf : pieceFlags (ctOf S env lo hi) (ptOf S env lo hi) (guardRunsI env lo hi betaTrueGuard) a b =
      some (tru, cf, pf))
    {i j k : ℕ} (hsel : selIdx I (I.dimInt fl) tru cf pf = some (i, j, k)) (x : ℝ)
    (hx1 : (a.toRat : ℝ) < x) (hx2 : x < (b.toRat : ℝ)) :
    (betaTypeTree S (fun d π σ => betaGainExprB0 S d π σ)).contAt env x =
      (betaGainExprB0 S (betaDims.getD i 0) (betaCutOrders.getD j []) (betaPlusOrders.getD k [])).contAt
        env x := by
  obtain ⟨ht, hc, hp⟩ := pieceFlags_some hpf
  obtain ⟨hi1, hj1, hk1⟩ := selIdx_some hsel
  have htrue : betaTrueGuard.cont env x ↔ tru = true :=
    readAt_sound env lo hi hl hh hpos betaTrueGuard a b ha hb tru ht x hx1 hx2
  have hd : ∀ d ∈ betaDims, (betaDimGuard S d).cont env x ↔ I.dimFlag (I.dimInt fl) d = true := by
    intro d _
    exact cont_of_single env a b ha hb ha0 _ _ (I.dimGuard_const S env a b hlt fl hfl d) x hx1 hx2
  have hcc : ∀ π ∈ betaCutOrders, (betaCutGuard S π).cont env x ↔
      chainFlag (fun x y => cf.getD (pairIdx4 x y) false) tru π = true := by
    intro π hπ
    rw [betaCutGuard_eq]
    apply betaChain_cont (cutGuardAt S) _ tru env x htrue
    intro a' b' ⟨pre, post, hpre⟩
    obtain ⟨hget, hlt12⟩ := adjOK4_adj π (adjOK4_orders π hπ) a' b' pre post hpre
    have hread := optList_getD (fun rs => readAt rs a b) [] false (ctOf S env lo hi) cf hc
      (pairIdx4 a' b') (by simpa [ctOf, cutPairs_length] using hlt12)
    have hct : (ctOf S env lo hi).getD (pairIdx4 a' b') [] =
        guardRunsI env lo hi (cutGuardAt S a' b') := by
      unfold ctOf
      rw [getD_map_of_lt _ cutPairs _ (by simpa [cutPairs_length] using hlt12) (0, 0), hget]
    rw [hct] at hread
    exact readAt_sound env lo hi hl hh hpos _ a b ha hb _ hread x hx1 hx2
  have hpp : ∀ σ ∈ betaPlusOrders, (betaPlusGuard S σ).cont env x ↔
      chainFlag (fun x y => pf.getD (pairIdx3 x y) false) tru σ = true := by
    intro σ hσ
    rw [betaPlusGuard_eq]
    apply betaChain_cont (plusGuardAt S) _ tru env x htrue
    intro a' b' ⟨pre, post, hpre⟩
    obtain ⟨hget, hlt6⟩ := adjOK3_adj σ (adjOK3_orders σ hσ) a' b' pre post hpre
    have hread := optList_getD (fun rs => readAt rs a b) [] false (ptOf S env lo hi) pf hp
      (pairIdx3 a' b') (by simpa [ptOf, plusPairs_length] using hlt6)
    have hct : (ptOf S env lo hi).getD (pairIdx3 a' b') [] =
        guardRunsI env lo hi (plusGuardAt S a' b') := by
      unfold ptOf
      rw [getD_map_of_lt _ plusPairs _ (by simpa [plusPairs_length] using hlt6) (0, 0), hget]
    rw [hct] at hread
    exact readAt_sound env lo hi hl hh hpos _ a b ha hb _ hread x hx1 hx2
  rw [betaTypeTree_cont S _ env x _ _ _ hd hcc hpp, hi1, hj1, hk1]

/-- The expression on the tree branch of the body. -/
def treeExpr (S : BetaScheme) : GExpr :=
  .add (betaAff (-2 * S.n) 0 0) (betaTypeTree S fun d π σ => betaGainExprB0 S d π σ)

/-- A piece is valid for the tree branch. -/
theorem pieceOut_valid (I : BetaAIface) (S : BetaScheme) {D : ℕ} (hD : 0 < D) (env : List ℤ)
    (lo hi : Pt) (hl : lo.Ok) (hh : hi.Ok) (hpos : 0 < lo.toRat) (a b : Pt) (ha : a.Ok) (hb : b.Ok)
    (hlt : a.lt b = true) (ha0 : 0 < a.toRat) (rs : List (R F))
    (h : pieceOut I S D env (ctOf S env lo hi) (ptOf S env lo hi)
      (guardRunsI env lo hi betaTrueGuard) a b = some rs) :
    ValidI D (fun x => (treeExpr S).contAt env x) a b rs := by
  unfold pieceOut at h
  cases hfl : I.floors S env a b with
  | none => simp [hfl] at h
  | some fl =>
  cases hbs : I.basisFrom S D env fl with
  | none => simp [hfl, hbs] at h
  | some basis =>
  cases hpf : pieceFlags (ctOf S env lo hi) (ptOf S env lo hi) (guardRunsI env lo hi betaTrueGuard) a b with
  | none => simp [hfl, hbs, hpf] at h
  | some flg =>
  obtain ⟨tru, cf, pf⟩ := flg
  cases hsel : selIdx I (I.dimInt fl) tru cf pf with
  | none => simp [hfl, hbs, hpf, hsel] at h
  | some ijk =>
  obtain ⟨i, j, k⟩ := ijk
  cases hx : compileAtI D env a b (betaAff (-2 * S.n) 0 0) with
  | none => simp only [hfl, hbs, hpf, hsel, hx] at h; cases h
  | some x =>
  simp only [hfl, hbs, hpf, hsel, hx, Option.some.injEq] at h
  subst h
  obtain ⟨hi1, hj1, hk1⟩ := selIdx_some hsel
  have hi7 : i < 7 := by simpa [betaDims_length] using firstIdx_lt _ _ _ hi1
  have hj24 : j < 24 := by simpa [betaCutOrders_length] using firstIdx_lt _ _ _ hj1
  have hk6 : k < 6 := by simpa [betaPlusOrders_length] using firstIdx_lt _ _ _ hk1
  have hleaf := I.leaf_eq S D env a b hlt fl basis hfl hbs i j k hi7 hj24 hk6
  have hadd : compileAtI D env a b (.add (betaAff (-2 * S.n) 0 0)
      (betaGainExprB0 S (betaDims.getD i 0) (betaCutOrders.getD j []) (betaPlusOrders.getD k []))) =
      some (overlay addF x (I.envelope a b ((I.weightAt i j k).map fun w => I.dotF w basis))) := by
    simp only [compileAtI, hx, hleaf, bind, Option.bind]
  have hv := validI_of_compileAtI hD _ env a b ha hb ha0 _ hadd
  refine validI_congr hv ?_
  intro y hy1 hy2
  have := tree_eq_leaf_on_piece I S env lo hi hl hh hpos a b ha hb hlt ha0 fl hfl hpf hsel y hy1 hy2
  simp only [GExpr.contAt, treeExpr, this]

/-! ### Tiling a window by pieces -/

/-- The run of a piece, for the partition statements. -/
def pieceKey (ab : Pt × Pt) : Run Unit := ⟨ab.1.toRat, ab.2.toRat, ()⟩

/-- Valid pieces tile to a valid list. -/
theorem validI_pieces {D : ℕ} (φ : ℝ → ℝ) (lo hi : Pt) (xs : List (Pt × Pt))
    (f : Pt → Pt → Option (List (R F)))
    (hP : Run.Partition lo.toRat hi.toRat (xs.map pieceKey))
    (hf : ∀ ab ∈ xs, ∀ rs, f ab.1 ab.2 = some rs → ValidI D φ ab.1 ab.2 rs)
    (rs : List (R F)) (h : flatMapO (fun ab : Pt × Pt => f ab.1 ab.2) xs = some rs) :
    ValidI D φ lo hi rs := by
  have hall := flatMapO_all_some _ xs rs h
  have hsp := flatMapO_spec (D := D) (fun ab : Pt × Pt => f ab.1 ab.2)
    (fun ab => ((f ab.1 ab.2).map (fun r => r.map (R.toRunF D))).getD []) xs rs (by
      intro ab hab r hr
      refine ⟨(hf ab hab r hr).1, ?_⟩
      simp [hr]) h
  refine ⟨hsp.1, ?_⟩
  unfold ValidP
  rw [hsp.2]
  refine ⟨partition_refine_key pieceKey lo.toRat hi.toRat xs _ hP ?_, ?_⟩
  · intro ab hab
    obtain ⟨c, hc⟩ := hall ab hab
    have := (hf ab hab c hc).2.1
    simp only [hc, Option.map_some, Option.getD_some]
    exact this
  · intro r hr x hx
    obtain ⟨ab, hab, hrp⟩ := List.mem_flatMap.mp hr
    obtain ⟨c, hc⟩ := hall ab hab
    simp only [hc, Option.map_some, Option.getD_some] at hrp
    exact (hf ab hab c hc).2.2 r hrp x hx

theorem partition_cons {α : Type} {lo m hi : ℚ} {rs : List (Run α)} (v : α) (hlm : lo < m)
    (hmh : m ≤ hi) (h : Run.Partition m hi rs) : Run.Partition lo hi (⟨lo, m, v⟩ :: rs) := by
  refine ⟨?_, ?_, ?_⟩
  · refine List.pairwise_cons.mpr ⟨?_, h.ordered⟩
    intro b hb
    exact (h.bounds b hb).1
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨le_rfl, hlm, hmh⟩
    · have hb := h.bounds r hr
      exact ⟨hlm.le.trans hb.1, hb.2.1, hb.2.2⟩
  · filter_upwards [h.covers, MeasureTheory.Measure.ae_ne MeasureTheory.volume (m : ℝ)] with x hx hne hw
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨_, List.mem_cons_self, ⟨hw.1, hlt⟩⟩
    · obtain ⟨r, hr, hxr⟩ := hx ⟨hgt, hw.2⟩
      exact ⟨r, List.mem_cons_of_mem _ hr, hxr⟩

def okPt (p : Pt) : Bool := decide (0 < p.den)

/-- The cuts are strictly increasing. -/
def chainLt : Pt → List Pt → Pt → Bool
  | a, [], hi => a.lt hi
  | a, c :: cs, hi => a.lt c && chainLt c cs hi

/-- The pieces between consecutive cuts. -/
def piecesOf : Pt → List Pt → Pt → List (Pt × Pt)
  | a, [], hi => [(a, hi)]
  | a, c :: cs, hi => (a, c) :: piecesOf c cs hi

theorem chainLt_lt : ∀ (m : List Pt) (a hi : Pt), a.Ok → hi.Ok → (∀ c ∈ m, c.Ok) →
    chainLt a m hi = true → a.toRat < hi.toRat
  | [], a, hi, ha, hh, _, h => (Pt.lt_iff ha hh).mp h
  | c :: cs, a, hi, ha, hh, hm, h => by
    simp only [chainLt, Bool.and_eq_true] at h
    have hc := hm c List.mem_cons_self
    have h1 := (Pt.lt_iff ha hc).mp h.1
    have h2 := chainLt_lt cs c hi hc hh (fun d hd => hm d (List.mem_cons_of_mem _ hd)) h.2
    exact h1.trans h2

theorem partition_pieces : ∀ (m : List Pt) (a hi : Pt), a.Ok → hi.Ok → (∀ c ∈ m, c.Ok) →
    chainLt a m hi = true →
    Run.Partition a.toRat hi.toRat ((piecesOf a m hi).map pieceKey) ∧
      ∀ ab ∈ piecesOf a m hi, ab.1.Ok ∧ ab.2.Ok ∧ ab.1.lt ab.2 = true
  | [], a, hi, ha, hh, _, h => by
    have hlt := (Pt.lt_iff ha hh).mp h
    simp only [piecesOf, List.map_cons, List.map_nil, pieceKey]
    refine ⟨⟨by simp [Run.Ordered], ?_, ?_⟩, ?_⟩
    · intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨le_rfl, hlt, le_rfl⟩
    · refine Filter.Eventually.of_forall ?_
      intro x hx
      exact ⟨_, List.mem_singleton_self _, hx⟩
    · intro ab hab
      simp only [List.mem_singleton] at hab
      subst hab
      exact ⟨ha, hh, h⟩
  | c :: cs, a, hi, ha, hh, hm, h => by
    simp only [chainLt, Bool.and_eq_true] at h
    have hc := hm c List.mem_cons_self
    have hcs : ∀ d ∈ cs, d.Ok := fun d hd => hm d (List.mem_cons_of_mem _ hd)
    obtain ⟨hP, hok⟩ := partition_pieces cs c hi hc hh hcs h.2
    have h1 := (Pt.lt_iff ha hc).mp h.1
    have h2 := chainLt_lt cs c hi hc hh hcs h.2
    refine ⟨?_, ?_⟩
    · simp only [piecesOf, List.map_cons, pieceKey]
      exact partition_cons () h1 h2.le hP
    · intro ab hab
      simp only [piecesOf, List.mem_cons] at hab
      rcases hab with rfl | hab
      · exact ⟨ha, hc, h.1⟩
      · exact hok ab hab

/-! ### The cuts of a window -/

def insPt (p : Pt) : List Pt → List Pt
  | [] => [p]
  | q :: qs => if p.lt q then p :: q :: qs else if p.eq q then q :: qs else q :: insPt p qs

def sortPts : List Pt → List Pt
  | [] => []
  | p :: ps => insPt p (sortPts ps)

def runPts {α : Type} (rs : List (R α)) : List Pt := rs.flatMap fun r => [r.lo, r.hi]

/-- The tree branch of a window, split at the crossings of the guard table. `none` declines. -/
def treeBranchI (I : BetaAIface) (S : BetaScheme) (D : ℕ) (env : List ℤ) (lo hi : Pt) :
    Option (List (R F)) :=
  let ct := ctOf S env lo hi
  let pt := ptOf S env lo hi
  let tt := guardRunsI env lo hi betaTrueGuard
  let m := (sortPts ((ct ++ pt ++ [tt]).flatMap runPts)).filter fun p => lo.lt p && p.lt hi
  if okPt lo && okPt hi && m.all okPt && chainLt lo m hi then
    flatMapO (fun ab : Pt × Pt => pieceOut I S D env ct pt tt ab.1 ab.2) (piecesOf lo m hi)
  else none

theorem treeBranchI_valid (I : BetaAIface) (S : BetaScheme) {D : ℕ} (hD : 0 < D) (env : List ℤ)
    (lo hi : Pt) (hl : lo.Ok) (hh : hi.Ok) (hpos : 0 < lo.toRat) (rs : List (R F))
    (h : treeBranchI I S D env lo hi = some rs) :
    ValidI D (fun x => (treeExpr S).contAt env x) lo hi rs := by
  unfold treeBranchI at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨_, _⟩, hm⟩, hch⟩ := hc
    have hmOk : ∀ c ∈ ((sortPts (((ctOf S env lo hi) ++ (ptOf S env lo hi) ++
        [guardRunsI env lo hi betaTrueGuard]).flatMap runPts)).filter fun p => lo.lt p && p.lt hi),
        c.Ok := by
      intro c hc'
      have := List.all_eq_true.mp hm c hc'
      simpa [okPt, Pt.Ok] using this
    obtain ⟨hP, hok⟩ := partition_pieces _ lo hi hl hh hmOk hch
    refine validI_pieces _ lo hi _ _ hP ?_ rs h
    intro ab hab r hr
    obtain ⟨hao, hbo, hlt⟩ := hok ab hab
    have hbd := hP.bounds (pieceKey ab) (List.mem_map.mpr ⟨ab, hab, rfl⟩)
    have ha0 : 0 < ab.1.toRat := lt_of_lt_of_le hpos hbd.1
    exact pieceOut_valid I S hD env lo hi hl hh hpos ab.1 ab.2 hao hbo hlt ha0 r hr
  · cases h

end CatalanCore.Uniform.Content.Generic.UR.BetaLHead
