module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLTailTree

/-! # Beta lookup tail, the walk over the plain world

`tree_of_wld`: in a plain world of one tree window, the plain compile of the type tree is the plain
image of the lookup's cells.  Dimension level: single pieces.  Cut and plus levels: `sel_walk`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.BetaLHead

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
  CatalanCore.Uniform.Content.Generic.HOL
open CatalanCore.Uniform.Content.Generic.UR.IntEval (Pt)

theorem firstIdx_congr {α : Type} (p q : α → Bool) :
    ∀ (L : List α), (∀ x ∈ L, p x = q x) → firstIdx p L = firstIdx q L
  | [], _ => rfl
  | a :: as, h => by
    simp only [firstIdx]
    rw [h a List.mem_cons_self, firstIdx_congr p q as (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem getD_take_lt (fl : List Bool) (n idx : ℕ) (h : idx < n) :
    (fl.take n).getD idx false = fl.getD idx false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]

theorem getD_drop_take (fl : List Bool) (idx : ℕ) (h : idx < 6) :
    ((fl.drop 12).take 6).getD idx false = fl.getD (12 + idx) false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, h, Nat.add_comm]

/-- Selection indices read from the flags. -/
def jsel (fl : List Bool) : Option ℕ :=
  firstIdx (chainFlag (fun x y => fl.getD (pairIdx4 x y) false) true) betaCutOrders

def ksel (fl : List Bool) : Option ℕ :=
  firstIdx (chainFlag (fun x y => fl.getD (12 + pairIdx3 x y) false) true) betaPlusOrders

theorem typeOf_eq (i : ℕ) (fl : List Bool) :
    typeOf i fl = (match jsel fl, ksel fl with | some j, some k => some (i, j, k) | _, _ => none) := by
  unfold typeOf jsel ksel
  dsimp only
  have h1 : firstIdx (chainFlag (fun x y => (fl.take 12).getD (pairIdx4 x y) false) true) betaCutOrders =
      firstIdx (chainFlag (fun x y => fl.getD (pairIdx4 x y) false) true) betaCutOrders := by
    apply firstIdx_congr
    intro π hπ
    apply chainFlag_congr
    intro a b pre post hp
    obtain ⟨_, hi⟩ := adjOK4_adj π (adjOK4_orders π hπ) a b pre post hp
    exact getD_take_lt fl 12 _ hi
  have h2 : firstIdx (chainFlag (fun x y => ((fl.drop 12).take 6).getD (pairIdx3 x y) false) true) betaPlusOrders =
      firstIdx (chainFlag (fun x y => fl.getD (12 + pairIdx3 x y) false) true) betaPlusOrders := by
    apply firstIdx_congr
    intro π hπ
    apply chainFlag_congr
    intro a b pre post hp
    obtain ⟨_, hi⟩ := adjOK3_adj π (adjOK3_orders π hπ) a b pre post hp
    exact getD_drop_take fl _ hi
  rw [h1, h2]
  generalize firstIdx (chainFlag (fun x y => fl.getD (pairIdx4 x y) false) true) betaCutOrders = a
  generalize firstIdx (chainFlag (fun x y => fl.getD (12 + pairIdx3 x y) false) true) betaPlusOrders = b
  cases a <;> cases b <;> rfl

theorem refine_single {α β : Type} (f : TailCompiler.Span → α → Option (TailCompiler.Series β))
    (u : TailCompiler.Span) (a : α) (r : TailCompiler.Series β) (hr : f u a = some r)
    (hc : TailCompiler.Cov u.lower u.upper r) :
    TailCompiler.refinePieces f [⟨u, a⟩] = some r := by
  have hall : r.all (fun y => u.contains y.span) = true := by
    simp only [List.all_eq_true]
    intro y hy
    have := TailCompiler.cov_mem hc y hy
    simp [TailCompiler.Span.contains, this.1, this.2]
  have := TailCompiler.refine_cons_some f ⟨u, a⟩ [] r [] hr hall (by simp [TailCompiler.refinePieces, TailCompiler.traverse])
  simpa using this

theorem select_single (P : ℚ) (env : List TailCompiler.Poly) (u : TailCompiler.Span)
    (g : ℕ → Guard) (f : ℕ → GExpr) :
    ∀ (L : List ℕ) (fs : List Bool) (m : ℕ) (ys : TailCompiler.Series TailCompiler.Score),
      m < L.length →
      (∀ n, n < L.length → TailCompiler.guardSeries P env u (g (L.getD n 0)) =
        some [⟨u, fs.getD n false⟩]) →
      firstIdx (fun b => b) fs = some m →
      TailCompiler.scoreSeries P env u (f (L.getD m 0)) = some ys →
      TailCompiler.Cov u.lower u.upper ys →
      TailCompiler.scoreSeries P env u (betaSelect g f L) = some ys
  | [], fs, m, ys, hm, _, _, _, _ => by simp at hm
  | x :: xs, fs, m, ys, hm, hg, hf, hs, hc => by
    cases fs with
    | nil => simp [firstIdx] at hf
    | cons b bs =>
      have hg0 := hg 0 (by simp)
      simp only [List.getD_cons_zero, List.getD_cons_zero] at hg0
      by_cases hb : b = true
      · subst hb
        have hm0 : m = 0 := by simpa [firstIdx] using hf.symm
        subst hm0
        simp only [List.getD_cons_zero] at hs
        simp only [betaSelect, TailCompiler.scoreSeries, hg0, bind, Option.bind]
        exact refine_single _ u true ys (by simpa using hs) hc
      · have hbf : b = false := by simpa using hb
        subst hbf
        simp only [firstIdx, Bool.false_eq_true, ↓reduceIte] at hf
        cases hr : firstIdx (fun b => b) bs with
        | none => simp [hr] at hf
        | some m' =>
          simp only [hr, Option.map_some, Option.some.injEq] at hf
          subst hf
          have ih := select_single P env u g f xs bs m' ys (by simpa using hm)
            (fun n hn => by
              have := hg (n + 1) (by simpa using hn)
              simpa using this) hr (by simpa using hs) hc
          simp only [betaSelect, TailCompiler.scoreSeries, hg0, bind, Option.bind]
          exact refine_single _ u false ys (by simpa using ih) hc


theorem list7 {β : Type} (l : List β) (h : l.length = 7) :
    ∃ a0 a1 a2 a3 a4 a5 a6, l = [a0, a1, a2, a3, a4, a5, a6] := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, rfl⟩

section walk

variable {S : BetaScheme} {P : ℚ} {env : List TailCompiler.Poly} {u : TailCompiler.Span}
  (W : Wld S P env u)

def Wld.pvC (a b : Fin 4) (t : ℚ) : Option Bool := TailCompiler.sat (W.tabs.getD (pairIdx4 a b) []) t
def Wld.pvP (a b : Fin 3) (t : ℚ) : Option Bool :=
  TailCompiler.sat (W.tabs.getD (12 + pairIdx3 a b) []) t
def Wld.reg (t : ℚ) : Prop := ∃ fl, TailCompiler.sat W.cells t = some fl

theorem Wld.cflag (t : ℚ) (t1 : u.lower < t) (t2 : t < u.upper) (fl : List Bool)
    (h : TailCompiler.sat W.cells t = some fl) (π : List (Fin 4)) (hπ : π ∈ betaCutOrders) :
    chainVal W.pvC π t = some (chainFlag (fun x y => fl.getD (pairIdx4 x y) false) true π) := by
  apply chainVal_flag
  intro a b pre post hp
  obtain ⟨_, hi⟩ := adjOK4_adj π (adjOK4_orders π hπ) a b pre post hp
  exact W.flags t t1 t2 fl h _ (by omega)

theorem Wld.pflag (t : ℚ) (t1 : u.lower < t) (t2 : t < u.upper) (fl : List Bool)
    (h : TailCompiler.sat W.cells t = some fl) (π : List (Fin 3)) (hπ : π ∈ betaPlusOrders) :
    chainVal W.pvP π t = some (chainFlag (fun x y => fl.getD (12 + pairIdx3 x y) false) true π) := by
  apply chainVal_flag
  intro a b pre post hp
  obtain ⟨_, hi⟩ := adjOK3_adj π (adjOK3_orders π hπ) a b pre post hp
  exact W.flags t t1 t2 fl h _ (by omega)

theorem Wld.cnone (t : ℚ) (t1 : u.lower < t) (t2 : t < u.upper) (π : List (Fin 4))
    (hπ : π ∈ betaCutOrders) (h : chainVal W.pvC π t = none) : TailCompiler.sat W.cells t = none := by
  obtain ⟨a, b, pre, post, hp, hn⟩ := chainVal_none _ t π h
  obtain ⟨_, hi⟩ := adjOK4_adj π (adjOK4_orders π hπ) a b pre post hp
  exact W.irreg t t1 t2 (pairIdx4 a b) (by omega) hn

theorem Wld.pnone (t : ℚ) (t1 : u.lower < t) (t2 : t < u.upper) (π : List (Fin 3))
    (hπ : π ∈ betaPlusOrders) (h : chainVal W.pvP π t = none) : TailCompiler.sat W.cells t = none := by
  obtain ⟨a, b, pre, post, hp, hn⟩ := chainVal_none _ t π h
  obtain ⟨_, hi⟩ := adjOK3_adj π (adjOK3_orders π hπ) a b pre post hp
  exact W.irreg t t1 t2 (12 + pairIdx3 a b) (by omega) hn

theorem Wld.chainC (π : List (Fin 4)) (hπ : π ∈ betaCutOrders) (w' : TailCompiler.Span)
    (h1 : u.lower ≤ w'.lower) (h2 : w'.upper ≤ u.upper) (hlt : w'.lower < w'.upper) :
    ∃ CH, TailCompiler.guardSeries P env w' (betaCutGuard S π) = some CH ∧
      TailCompiler.Cov w'.lower w'.upper CH ∧ ∀ t, w'.lower < t → t < w'.upper →
        TailCompiler.sat CH t = chainVal W.pvC π t := by
  rw [betaCutGuard_eq]
  apply chain_series P env (cutGuardAt S) W.pvC w' hlt π
  intro a b pre post hp
  obtain ⟨hq, hi⟩ := adjOK4_adj π (adjOK4_orders π hπ) a b pre post hp
  have hg := W.cutT (pairIdx4 a b) hi
  rw [hq] at hg
  obtain ⟨G, hG, hc, hs⟩ := table_restrict P env (betaCmpAff S (betaCutSC a) (betaCutSC b))
    (decide (¬ a ≤ b)) u w' hlt h1 h2 _ hg
  exact ⟨G, hG, hc, fun t t1 t2 => by rw [hs t t1 t2]; rfl⟩

theorem Wld.chainP (π : List (Fin 3)) (hπ : π ∈ betaPlusOrders) (w' : TailCompiler.Span)
    (h1 : u.lower ≤ w'.lower) (h2 : w'.upper ≤ u.upper) (hlt : w'.lower < w'.upper) :
    ∃ CH, TailCompiler.guardSeries P env w' (betaPlusGuard S π) = some CH ∧
      TailCompiler.Cov w'.lower w'.upper CH ∧ ∀ t, w'.lower < t → t < w'.upper →
        TailCompiler.sat CH t = chainVal W.pvP π t := by
  rw [betaPlusGuard_eq]
  apply chain_series P env (plusGuardAt S) W.pvP w' hlt π
  intro a b pre post hp
  obtain ⟨hq, hi⟩ := adjOK3_adj π (adjOK3_orders π hπ) a b pre post hp
  have hg := W.plusT (pairIdx3 a b) hi
  rw [hq] at hg
  obtain ⟨G, hG, hc, hs⟩ := table_restrict P env (betaCmpAff S (betaPlusSC a) (betaPlusSC b))
    (decide (¬ a ≤ b)) u w' hlt h1 h2 _ hg
  exact ⟨G, hG, hc, fun t t1 t2 => by rw [hs t t1 t2]; rfl⟩

end walk


section main

variable {S : BetaScheme} {P : ℚ} {env : List TailCompiler.Poly} {u : TailCompiler.Span}
  (W : Wld S P env u)

theorem Wld.reg_int (t : ℚ) (fl : List Bool) (h : TailCompiler.sat W.cells t = some fl) :
    u.lower < t ∧ t < u.upper := by
  constructor
  · by_contra hh
    rw [TailCompiler.Cov.sat_le W.cov t (not_lt.mp hh)] at h; simp at h
  · by_contra hh
    rw [TailCompiler.Cov.sat_ge W.cov t (not_lt.mp hh)] at h; simp at h

/-- Every regular point has a cell with a type. -/
theorem Wld.typed (t : ℚ) (fl : List Bool) (h : TailCompiler.sat W.cells t = some fl) :
    typeOf W.i fl ≠ none := by
  obtain ⟨c, hc, a1, a2, a3⟩ := TailCompiler.sat_some_piece h
  obtain ⟨r, hr, _⟩ := W.rules.2.1 c hc
  unfold leafP at hr
  rw [a3] at hr
  intro hn
  rw [hn] at hr
  simp at hr

theorem Wld.tree :
    TailCompiler.scoreSeries P env u (betaTypeTree S fun d π σ => betaGainExprB0 S d π σ) =
      some W.ysL := by
  classical
  obtain ⟨hcovL, hex, hpc, hbd⟩ := W.rules
  let reg : ℚ → Prop := W.reg
  let d : ℕ := betaDims.getD W.i 0
  have hlt := W.u_lt
  have htyp : ∀ t, u.lower < t → t < u.upper → ∀ fl, TailCompiler.sat W.cells t = some fl →
      ∃ j k, jsel fl = some j ∧ ksel fl = some k := by
    intro t t1 t2 fl h
    have := W.typed t fl h
    rw [typeOf_eq] at this
    cases hj : jsel fl with
    | none => simp [hj] at this
    | some j =>
      cases hk : ksel fl with
      | none => simp [hj, hk] at this
      | some k => exact ⟨j, k, rfl, rfl⟩
  -- the cut level
  have hcut : ∃ ys, TailCompiler.scoreSeries P env u
      (betaSelect (betaCutGuard S) (fun π => betaSelect (betaPlusGuard S)
        (fun σ => betaGainExprB0 S d π σ) betaPlusOrders) betaCutOrders) = some ys ∧
      TailCompiler.Cov u.lower u.upper ys ∧
      ∀ t, u.lower < t → t < u.upper → TailCompiler.sat ys t = TailCompiler.sat W.ysL t := by
    have hu0 : GoodW u W.reg (fun _ => True) u :=
      ⟨hlt, le_rfl, le_rfl, Or.inl rfl, Or.inl rfl, fun _ _ _ _ => trivial⟩
    have hsel : ∀ t, u.lower < t → t < u.upper → W.reg t →
        ∃ j k fl, TailCompiler.sat W.cells t = some fl ∧ jsel fl = some j ∧ ksel fl = some k := by
      intro t t1 t2 ⟨fl, h⟩
      obtain ⟨j, k, hj, hk⟩ := htyp t t1 t2 fl h
      exact ⟨j, k, fl, h, hj, hk⟩
    refine sel_walk P env u W.reg (fun _ => True) (betaCutGuard S)
      (fun π => betaSelect (betaPlusGuard S) (fun σ => betaGainExprB0 S d π σ) betaPlusOrders)
      (fun π t => chainVal W.pvC π t) (fun t => TailCompiler.sat W.ysL t) betaCutOrders ?_ ?_ ?_ ?_ ?_ betaCutOrders [] rfl u hu0 ?_
    · intro x hx w' hw'
      exact W.chainC x hx w' hw'.lo hw'.hi hw'.lt
    · intro t ⟨fl, h⟩ x hx
      obtain ⟨t1, t2⟩ := W.reg_int t fl h
      exact ⟨_, W.cflag t t1 t2 fl h x hx⟩
    · intro x hx t t1 t2 hn
      exact hbd t t1 t2 (W.cnone t t1 t2 x hx hn)
    · intro w' hw'
      obtain ⟨t, a1, a2, a3⟩ := W.reg_exists w'.lower w'.upper hw'.lt hw'.lo hw'.hi
      exact ⟨t, a1, a2, a3⟩
    · intro pre π post hL w' hw' hpre
      let Cx' : ℚ → Prop := fun t =>
        (∀ y ∈ pre, chainVal W.pvC y t = some false) ∧ chainVal W.pvC π t = some true
      have hw'' : GoodW u W.reg Cx' w' := ⟨hw'.lt, hw'.lo, hw'.hi, hw'.endL, hw'.endU, hpre⟩
      have hπ : π ∈ betaCutOrders := by rw [hL]; simp
      refine sel_walk P env u W.reg Cx' (betaPlusGuard S) (fun σ => betaGainExprB0 S d π σ)
        (fun σ t => chainVal W.pvP σ t) (fun t => TailCompiler.sat W.ysL t) betaPlusOrders
        ?_ ?_ ?_ ?_ ?_ betaPlusOrders [] rfl w' hw'' ?_
      · intro x hx w'' hw''
        exact W.chainP x hx w'' hw''.lo hw''.hi hw''.lt
      · intro t ⟨fl, h⟩ x hx
        obtain ⟨t1, t2⟩ := W.reg_int t fl h
        exact ⟨_, W.pflag t t1 t2 fl h x hx⟩
      · intro x hx t t1 t2 hn
        exact hbd t t1 t2 (W.pnone t t1 t2 x hx hn)
      · intro w'' hw''
        obtain ⟨t, a1, a2, a3⟩ := W.reg_exists w''.lower w''.upper hw''.lt hw''.lo hw''.hi
        exact ⟨t, a1, a2, a3⟩
      · intro pre' σ post' hLp w'' hw'' hpre'
        have hσ : σ ∈ betaPlusOrders := by rw [hLp]; simp
        have hty : ∀ t, w''.lower < t → t < w''.upper → ∀ a, TailCompiler.sat W.cells t = some a →
            typeOf W.i a = some (W.i, pre.length, pre'.length) := by
          intro t t1 t2 a ha
          have u1 : u.lower < t := by linarith [hw''.lo]
          have u2 : t < u.upper := by linarith [hw''.hi]
          obtain ⟨hc1, hc2⟩ := hw''.ctx t t1 t2 ⟨a, ha⟩
          obtain ⟨hp1, hp2⟩ := hpre' t t1 t2 ⟨a, ha⟩
          have hj : jsel a = some pre.length := by
            unfold jsel
            rw [hL]
            apply firstIdx_decomp
            · intro y hy
              have hyc : y ∈ betaCutOrders := by rw [hL]; exact List.mem_append_left _ hy
              have := hc1 y hy
              rw [W.cflag t u1 u2 a ha y hyc] at this
              simpa using this
            · have := hc2
              rw [W.cflag t u1 u2 a ha π hπ] at this
              simpa using this
          have hk : ksel a = some pre'.length := by
            unfold ksel
            rw [hLp]
            apply firstIdx_decomp
            · intro y hy
              have hyc : y ∈ betaPlusOrders := by rw [hLp]; exact List.mem_append_left _ hy
              have := hp1 y hy
              rw [W.pflag t u1 u2 a ha y hyc] at this
              simpa using this
            · have := hp2
              rw [W.pflag t u1 u2 a ha σ hσ] at this
              simpa using this
          rw [typeOf_eq, hj, hk]
        obtain ⟨t0, a1, a2, a3⟩ := W.reg_exists w''.lower w''.upper hw''.lt hw''.lo hw''.hi
        obtain ⟨fl0, hfl0⟩ := a3
        have eL : w''.lower = u.lower ∨ TailCompiler.sat W.cells w''.lower = none := by
          rcases hw''.endL with h | h
          · exact Or.inl h
          · right
            cases hs : TailCompiler.sat W.cells w''.lower with
            | none => rfl
            | some a => exact absurd ⟨a, hs⟩ h
        have eU : w''.upper = u.upper ∨ TailCompiler.sat W.cells w''.upper = none := by
          rcases hw''.endU with h | h
          · exact Or.inl h
          · right
            cases hs : TailCompiler.sat W.cells w''.upper with
            | none => rfl
            | some a => exact absurd ⟨a, hs⟩ h
        obtain ⟨c, hcm, hcs, hct⟩ := IntEval.Tail.cell_of_window (typeOf W.i) u W.cells W.cov W.adj w''
          (some (W.i, pre.length, pre'.length)) hw''.lt hw''.lo hw''.hi eL eU
          (fun t t1 t2 a ha => hty t t1 t2 a ha) ⟨t0, fl0, a1, a2, hfl0⟩
        obtain ⟨r, hr, hrc⟩ := W.rules.2.1 c hcm
        have hπg : betaCutOrders.getD pre.length [] = π := by rw [hL]; simp
        have hσg : betaPlusOrders.getD pre'.length [] = σ := by rw [hLp]; simp
        refine ⟨r, ?_, ?_, ?_⟩
        · obtain ⟨r0, r1, r2, r3, r4, r5, r6, hrv⟩ := list7 W.rvQ W.rvQ_len
          have hres'' : ∀ κ : Fin 7, TailCompiler.residueSeries P env w'' (betaForm S κ) =
              some [⟨w'', ([r0, r1, r2, r3, r4, r5, r6] : List TailCompiler.Score).getD κ.val
                TailCompiler.Score.zero⟩] := by
            intro κ
            have := TailCompiler.residueSeries_single P env u w'' (betaForm S κ) _ (W.res κ) hw''.lt hw''.lo hw''.hi
            rw [hrv] at this
            exact this
          rw [leaf_plain S P env w'' r0 r1 r2 r3 r4 r5 r6 hw''.lt hres'' d π σ]
          unfold leafP at hr
          rw [hct, hcs, hrv] at hr
          simp only [hπg, hσg] at hr
          exact hr
        · rw [hcs] at hrc
          exact hrc
        · intro t t1 t2
          exact (W.rules.2.2.1 c hcm r hr t (by rw [hcs]; exact t1) (by rw [hcs]; exact t2)).symm
      · intro t t1 t2 hreg
        obtain ⟨j, k, fl, h, hj, hk⟩ := hsel t (by linarith [hw'.lo]) (by linarith [hw'.hi]) hreg
        refine ⟨by simp, ?_⟩
        obtain ⟨pre', x, post', e1, e2, e3, e4⟩ := firstIdx_spec _ _ _ hk
        have hx : x ∈ betaPlusOrders := by rw [e1]; simp
        refine ⟨x, hx, ?_⟩
        rw [W.pflag t (by linarith [hw'.lo]) (by linarith [hw'.hi]) fl h x hx, e4]
    · intro t t1 t2 hreg
      obtain ⟨j, k, fl, h, hj, hk⟩ := hsel t t1 t2 hreg
      refine ⟨by simp, ?_⟩
      obtain ⟨pre, x, post, e1, e2, e3, e4⟩ := firstIdx_spec _ _ _ hj
      have hx : x ∈ betaCutOrders := by rw [e1]; simp
      refine ⟨x, hx, ?_⟩
      rw [W.cflag t t1 t2 fl h x hx, e4]
  obtain ⟨ys, hys, hyc, hyt⟩ := hcut
  have hEq : ys = W.ysL := TailCompiler.Cov.ext hyc hcovL hyt
  subst hEq
  -- the dimension level
  unfold betaTypeTree
  apply select_single P env u (betaDimGuard S) _ betaDims W.dimf W.i W.ysL (by have := firstIdx_lt _ _ _ W.fi; have := W.dimf_len; simp [betaDims]; omega)
  · intro n hn
    exact W.dim n (by simpa [betaDims] using hn)
  · exact W.fi
  · exact hys
  · exact hyc

end main

end CatalanCore.Uniform.Content.Generic.UR.BetaLHead
