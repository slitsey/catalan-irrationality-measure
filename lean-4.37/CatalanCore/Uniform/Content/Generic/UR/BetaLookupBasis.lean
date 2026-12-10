module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntConst
public import CatalanCore.Uniform.Content.Generic.UR.BetaTypeGuards

/-! # Beta shared lookup: the per-window basis and guard tables

On a window `[lo, hi]` where every table entry is one run, the Beta type tree is decided by
two tables read once per window:
* the **basis** `[P, M, R₀, …, R₆]` (`betaBasisFrom`): `P = (0, D)` (the form `p`), `M = (0, D/2)`
  (the form `p/2`) and the seven residue forms `R_k = compileAtI (betaRes S k)`, whose floors
  come from `betaFloors` (the seven floor runs of the window);
* the **flags** (`betaFlagsOf`): `true-guard :: 12 ordered cut comparisons ++ 6 ordered plus
  comparisons`, each one run on the window.

`betaCutGuard_const`, `betaPlusGuard_const` and `betaDimGuard_const` prove that the three
selection guards of the type tree are the constants read from these tables;
`betaTypeTree_const` is the whole selection: `compileAtI` of the type tree is `compileAtI` of the
leaf at the indices `betaSelIdx3`.  All statements are at the integer run level and hold for every
design `S`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric
open CatalanCore.Uniform.Content.Generic.UR.IntEval

noncomputable section

/-! ### Floors, residue forms, the basis -/

def betaKs : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]

/-- The floor of the `k`th form on the window, if it is one run on all of `[lo, hi]`. -/
def betaFloorOf (S : BetaScheme) (env : List ℤ) (lo hi : Pt) (k : Fin 7) : Option ℤ :=
  single1 lo hi (floorRunsI env lo hi (betaForm S k).toAffine)

/-- The seven floors of a window. -/
def betaFloors (S : BetaScheme) (env : List ℤ) (lo hi : Pt) : Option (List ℤ) :=
  optAll (betaKs.map (betaFloorOf S env lo hi))

/-- The residue form, as `compileAtI` builds it for `.residue (betaForm S k)` on a one-run floor. -/
def betaResOf (S : BetaScheme) (D : ℕ) (env : List ℤ) (k : Fin 7) (fl : ℤ) : Option F := do
  let u ← cD D (betaForm S k).slope env
  let ic ← cD D (betaForm S k).intercept env
  some (u, ic - fl * (D : ℤ))

def betaRes7 (S : BetaScheme) (D : ℕ) (env : List ℤ) (fl : List ℤ) : Option (List F) :=
  optAll ((betaKs.zip fl).map fun kz => betaResOf S D env kz.1 kz.2)

/-- `[P, M, R₀, …, R₆]` with `P = (0, D)`, `M = (0, D/2)`; `none` unless `D` is even. -/
def betaBasisFrom (S : BetaScheme) (D : ℕ) (env : List ℤ) (fl : List ℤ) : Option (List F) :=
  if D % 2 = 0 then
    (betaRes7 S D env fl).map fun rs => ((0 : ℤ), (D : ℤ)) :: ((0 : ℤ), ((D / 2 : ℕ) : ℤ)) :: rs
  else none

/-- `b` is the basis of the window: `P`, `M` and the seven residue forms, each the one-run
compile of `betaRes S k`. -/
def BetaBasisOK (S : BetaScheme) (D : ℕ) (env : List ℤ) (lo hi : Pt) (b : List F) : Prop :=
  D % 2 = 0 ∧ ∃ rs : List F, rs.length = 7 ∧
    b = ((0 : ℤ), (D : ℤ)) :: ((0 : ℤ), ((D / 2 : ℕ) : ℤ)) :: rs ∧
    ∀ k : Fin 7, compileAtI D env lo hi (betaRes S k) =
      some [⟨lo, hi, rs.getD k.val ((0 : ℤ), (0 : ℤ))⟩]

theorem betaKs_getElem (k : Fin 7) (h : k.val < betaKs.length) : betaKs[k.val] = k := by
  fin_cases k <;> rfl

theorem betaFloors_spec (S : BetaScheme) (env : List ℤ) (lo hi : Pt) (fl : List ℤ)
    (h : betaFloors S env lo hi = some fl) :
    fl.length = 7 ∧ ∀ k : Fin 7,
      floorRunsI env lo hi (betaForm S k).toAffine = [⟨lo, hi, fl.getD k.val 0⟩] := by
  obtain ⟨hl, hi'⟩ := optAll_map_spec _ _ _ h
  refine ⟨by simpa [betaKs] using hl, ?_⟩
  intro k
  have hk : k.val < betaKs.length := by simp [betaKs]
  have hk2 : k.val < fl.length := by rw [hl]; exact hk
  have := hi' k.val hk hk2
  rw [betaKs_getElem k hk] at this
  have e := single1_spec (by simpa [betaFloorOf] using this)
  rw [e, List.getD_eq_getElem _ _ hk2]

theorem betaRes7_spec' (S : BetaScheme) (D : ℕ) (env : List ℤ) (fl : List ℤ) (hfl : fl.length = 7)
    (rs : List F) (h : betaRes7 S D env fl = some rs) :
    rs.length = 7 ∧ ∀ k : Fin 7, betaResOf S D env k (fl.getD k.val 0) = some (rs.getD k.val (0, 0)) := by
  obtain ⟨hl, hi'⟩ := optAll_map_spec _ _ _ h
  have hz : (betaKs.zip fl).length = 7 := by simp [betaKs, hfl]
  refine ⟨by simpa [hz] using hl, ?_⟩
  intro k
  have hk : k.val < (betaKs.zip fl).length := by rw [hz]; exact k.isLt
  have hk2 : k.val < rs.length := by rw [hl]; exact hk
  have := hi' k.val hk hk2
  have hkk : k.val < betaKs.length := by simp [betaKs]
  have hkf : k.val < fl.length := by rw [hfl]; exact k.isLt
  simp only [List.getElem_zip, betaKs_getElem k hkk] at this
  rw [List.getD_eq_getElem _ _ hk2, List.getD_eq_getElem _ _ hkf]
  exact this

theorem betaBasis_ok (S : BetaScheme) (D : ℕ) (env : List ℤ) (lo hi : Pt) (fl : List ℤ)
    (b : List F) (hfl : betaFloors S env lo hi = some fl) (hb : betaBasisFrom S D env fl = some b) :
    BetaBasisOK S D env lo hi b := by
  obtain ⟨hlen, hrun⟩ := betaFloors_spec S env lo hi fl hfl
  unfold betaBasisFrom at hb
  split at hb
  · rename_i hD
    cases hr : betaRes7 S D env fl with
    | none => simp [hr] at hb
    | some rs =>
      simp only [hr, Option.map_some, Option.some.injEq] at hb
      obtain ⟨hrl, hres⟩ := betaRes7_spec' S D env fl hlen rs hr
      refine ⟨hD, rs, hrl, hb.symm, ?_⟩
      intro k
      have h1 := hres k
      unfold betaResOf at h1
      cases hu : cD D (betaForm S k).slope env with
      | none => simp [hu] at h1
      | some u =>
        cases hic : cD D (betaForm S k).intercept env with
        | none => simp [hu, hic] at h1
        | some ic =>
          simp only [hu, hic, bind, Option.bind, Option.some.injEq] at h1
          have := compileAtI_residue_const D env lo hi (betaForm S k) (fl.getD k.val 0) u ic
            (hrun k) hu hic
          unfold betaRes
          rw [this, h1]
  · simp at hb

/-! ### Guard flags -/

def betaCutPairs : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2)]

def betaPlusPairs : List (Fin 3 × Fin 3) := [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]

def betaCutGuardAt (S : BetaScheme) (a b : Fin 4) : Guard :=
  betaCmp S (betaCutSC a) (betaCutSC b) (decide (¬ a ≤ b))

def betaPlusGuardAt (S : BetaScheme) (a b : Fin 3) : Guard :=
  betaCmp S (betaPlusSC a) (betaPlusSC b) (decide (¬ a ≤ b))

/-- The value of a guard that is one run on `[lo, hi]`. -/
def betaFlagOf (env : List ℤ) (lo hi : Pt) (g : Guard) : Option Bool :=
  single1 lo hi (guardRunsI env lo hi g)

/-- `true-flag :: 12 cut flags ++ 6 plus flags`. -/
def betaFlagsOf (S : BetaScheme) (env : List ℤ) (lo hi : Pt) : Option (List Bool) := do
  let cf ← optAll (betaCutPairs.map fun ab => betaFlagOf env lo hi (betaCutGuardAt S ab.1 ab.2))
  let pf ← optAll (betaPlusPairs.map fun ab => betaFlagOf env lo hi (betaPlusGuardAt S ab.1 ab.2))
  let tru ← betaFlagOf env lo hi betaTrueGuard
  some (tru :: cf ++ pf)

def pairIdx4 (a b : Fin 4) : ℕ := a.val * 3 + (if b.val < a.val then b.val else b.val - 1)
def pairIdx3 (a b : Fin 3) : ℕ := a.val * 2 + (if b.val < a.val then b.val else b.val - 1)

def betaFlagTrue (fs : List Bool) : Bool := fs.headD true
def betaFlagCut (fs : List Bool) (a b : Fin 4) : Bool := fs.getD (1 + pairIdx4 a b) false
def betaFlagPlus (fs : List Bool) (a b : Fin 3) : Bool := fs.getD (13 + pairIdx3 a b) false

def betaChainFlag {α : Type} (fl : α → α → Bool) (tru : Bool) : List α → Bool
  | a :: b :: rest => fl a b && betaChainFlag fl tru (b :: rest)
  | _ => tru

def betaCutChain (fs : List Bool) (π : List (Fin 4)) : Bool :=
  betaChainFlag (betaFlagCut fs) (betaFlagTrue fs) π

def betaPlusChain (fs : List Bool) (σ : List (Fin 3)) : Bool :=
  betaChainFlag (betaFlagPlus fs) (betaFlagTrue fs) σ

def betaDimInt (fl : List ℤ) : ℤ :=
  5 + 2 * fl.getD 3 0 - fl.getD 1 0 - 2 * fl.getD 2 0 + fl.getD 0 0 + fl.getD 4 0 -
    fl.getD 5 0 - fl.getD 6 0

def betaDimFlag (dimI : ℤ) (d : ℕ) : Bool := decide ((d : ℤ) ≤ dimI) && decide (dimI ≤ (d : ℤ))

theorem betaCutPairs_get (a b : Fin 4) (hab : a ≠ b) :
    pairIdx4 a b < 12 ∧ betaCutPairs.getD (pairIdx4 a b) (0, 0) = (a, b) := by
  revert a b; decide

theorem betaPlusPairs_get (a b : Fin 3) (hab : a ≠ b) :
    pairIdx3 a b < 6 ∧ betaPlusPairs.getD (pairIdx3 a b) (0, 0) = (a, b) := by
  revert a b; decide

theorem betaFlagsOf_spec (S : BetaScheme) (env : List ℤ) (lo hi : Pt) (fs : List Bool)
    (h : betaFlagsOf S env lo hi = some fs) :
    ∃ cf pf tru,
      optAll (betaCutPairs.map fun ab => betaFlagOf env lo hi (betaCutGuardAt S ab.1 ab.2)) = some cf ∧
      optAll (betaPlusPairs.map fun ab => betaFlagOf env lo hi (betaPlusGuardAt S ab.1 ab.2)) = some pf ∧
      betaFlagOf env lo hi betaTrueGuard = some tru ∧ fs = tru :: cf ++ pf := by
  unfold betaFlagsOf at h
  cases hc : optAll (betaCutPairs.map fun ab => betaFlagOf env lo hi (betaCutGuardAt S ab.1 ab.2)) with
  | none => simp [hc] at h
  | some cf =>
    cases hp : optAll (betaPlusPairs.map fun ab => betaFlagOf env lo hi (betaPlusGuardAt S ab.1 ab.2)) with
    | none => simp [hc, hp] at h
    | some pf =>
      cases ht : betaFlagOf env lo hi betaTrueGuard with
      | none => simp [hc, hp, ht] at h
      | some tru =>
        simp only [hc, hp, ht, bind, Option.bind, Option.some.injEq] at h
        exact ⟨cf, pf, tru, rfl, rfl, rfl, h.symm⟩

theorem betaFlag_cut (S : BetaScheme) (env : List ℤ) (lo hi : Pt) (fs : List Bool)
    (hfs : betaFlagsOf S env lo hi = some fs) (a b : Fin 4) (hab : a ≠ b) :
    guardRunsI env lo hi (betaCutGuardAt S a b) = [⟨lo, hi, betaFlagCut fs a b⟩] := by
  obtain ⟨cf, pf, tru, hc, hp, ht, hfe⟩ := betaFlagsOf_spec S env lo hi fs hfs
  obtain ⟨hl, hi'⟩ := optAll_map_spec _ _ _ hc
  obtain ⟨hlt, hget⟩ := betaCutPairs_get a b hab
  have hlt' : pairIdx4 a b < betaCutPairs.length := by simpa [betaCutPairs] using hlt
  have hlt2 : pairIdx4 a b < cf.length := by rw [hl]; exact hlt'
  have := hi' _ hlt' hlt2
  have e : betaCutPairs[pairIdx4 a b] = (a, b) := by
    rw [← hget, List.getD_eq_getElem _ _ hlt']
  rw [e] at this
  have e2 := single1_spec (by simpa [betaFlagOf] using this)
  rw [e2]
  have : betaFlagCut fs a b = cf[pairIdx4 a b] := by
    subst hfe
    unfold betaFlagCut
    rw [List.getD_eq_getElem?_getD]
    have e1 : 1 + pairIdx4 a b = pairIdx4 a b + 1 := by omega
    rw [e1, List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left hlt2]
    simp [hlt2]
  rw [this]

theorem betaFlag_plus (S : BetaScheme) (env : List ℤ) (lo hi : Pt) (fs : List Bool)
    (hfs : betaFlagsOf S env lo hi = some fs) (a b : Fin 3) (hab : a ≠ b) :
    guardRunsI env lo hi (betaPlusGuardAt S a b) = [⟨lo, hi, betaFlagPlus fs a b⟩] := by
  obtain ⟨cf, pf, tru, hc, hp, ht, hfe⟩ := betaFlagsOf_spec S env lo hi fs hfs
  obtain ⟨hl, hi'⟩ := optAll_map_spec _ _ _ hp
  obtain ⟨hlc, _⟩ := optAll_map_spec _ _ _ hc
  obtain ⟨hlt, hget⟩ := betaPlusPairs_get a b hab
  have hlt' : pairIdx3 a b < betaPlusPairs.length := by simpa [betaPlusPairs] using hlt
  have hlt2 : pairIdx3 a b < pf.length := by rw [hl]; exact hlt'
  have := hi' _ hlt' hlt2
  have e : betaPlusPairs[pairIdx3 a b] = (a, b) := by
    rw [← hget, List.getD_eq_getElem _ _ hlt']
  rw [e] at this
  have e2 := single1_spec (by simpa [betaFlagOf] using this)
  rw [e2]
  have hcl : cf.length = 12 := by simpa [betaCutPairs] using hlc
  have : betaFlagPlus fs a b = pf[pairIdx3 a b] := by
    subst hfe
    unfold betaFlagPlus
    rw [List.getD_eq_getElem?_getD]
    have e1 : (13 + pairIdx3 a b) = (cf.length + pairIdx3 a b) + 1 := by omega
    rw [e1, List.cons_append, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
    simp [hlt2]
  rw [this]

theorem betaFlag_true (S : BetaScheme) (env : List ℤ) (lo hi : Pt) (fs : List Bool)
    (hfs : betaFlagsOf S env lo hi = some fs) :
    guardRunsI env lo hi betaTrueGuard = [⟨lo, hi, betaFlagTrue fs⟩] := by
  obtain ⟨cf, pf, tru, hc, hp, ht, hfe⟩ := betaFlagsOf_spec S env lo hi fs hfs
  have e := single1_spec (by simpa [betaFlagOf] using ht)
  rw [e]
  subst hfe
  rfl

/-! ### The chain guards -/

theorem betaChainGuard_const {α : Type} (g : α → α → Guard) (fl : α → α → Bool) (tru : Bool)
    (env : List ℤ) {lo hi : Pt} (hlt : lo.lt hi = true)
    (ht : guardRunsI env lo hi betaTrueGuard = [⟨lo, hi, tru⟩])
    (hg : ∀ a b, a ≠ b → guardRunsI env lo hi (g a b) = [⟨lo, hi, fl a b⟩])
    [DecidableEq α] :
    ∀ π : List α, adjAll (fun a b => decide (a ≠ b)) π = true →
      guardRunsI env lo hi (betaChainGuard g π) = [⟨lo, hi, betaChainFlag fl tru π⟩]
  | [], _ => by simpa [betaChainGuard, betaChainFlag] using ht
  | [a], _ => by simpa [betaChainGuard, betaChainFlag] using ht
  | a :: b :: rest, h => by
    simp only [adjAll, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [betaChainGuard, betaChainFlag]
    exact guardRunsI_and_const env hlt _ _ _ _ (hg a b h.1)
      (betaChainGuard_const g fl tru env hlt ht hg (b :: rest) h.2)

theorem betaCutGuard_const (S : BetaScheme) (env : List ℤ) {lo hi : Pt} (hlt : lo.lt hi = true)
    (fs : List Bool) (hfs : betaFlagsOf S env lo hi = some fs) (π : List (Fin 4))
    (hπ : π ∈ betaCutOrders) :
    guardRunsI env lo hi (betaCutGuard S π) = [⟨lo, hi, betaCutChain fs π⟩] := by
  have hadj : ∀ π ∈ betaCutOrders, adjAll (fun a b => decide (a ≠ b)) π = true := by decide
  exact betaChainGuard_const (betaCutGuardAt S) (betaFlagCut fs) (betaFlagTrue fs) env hlt
    (betaFlag_true S env lo hi fs hfs) (fun a b hab => betaFlag_cut S env lo hi fs hfs a b hab)
    π (hadj π hπ)

theorem betaPlusGuard_const (S : BetaScheme) (env : List ℤ) {lo hi : Pt} (hlt : lo.lt hi = true)
    (fs : List Bool) (hfs : betaFlagsOf S env lo hi = some fs) (σ : List (Fin 3))
    (hσ : σ ∈ betaPlusOrders) :
    guardRunsI env lo hi (betaPlusGuard S σ) = [⟨lo, hi, betaPlusChain fs σ⟩] := by
  have hadj : ∀ σ ∈ betaPlusOrders, adjAll (fun a b => decide (a ≠ b)) σ = true := by decide
  exact betaChainGuard_const (betaPlusGuardAt S) (betaFlagPlus fs) (betaFlagTrue fs) env hlt
    (betaFlag_true S env lo hi fs hfs) (fun a b hab => betaFlag_plus S env lo hi fs hfs a b hab)
    σ (hadj σ hσ)

/-! ### The dimension guard -/

theorem betaDimI_const (S : BetaScheme) (env : List ℤ) {lo hi : Pt} (hlt : lo.lt hi = true)
    (fl : List ℤ) (hfl : betaFloors S env lo hi = some fl) :
    integerRunsI env lo hi (betaDimI S) = [⟨lo, hi, betaDimInt fl⟩] := by
  obtain ⟨_, hrun⟩ := betaFloors_spec S env lo hi fl hfl
  have f : ∀ k : Fin 7, integerRunsI env lo hi (.floor (betaForm S k).toAffine) =
      [⟨lo, hi, fl.getD k.val 0⟩] := fun k => hrun k
  have c : ∀ z : ℤ, integerRunsI env lo hi (.coefficient (.constant z)) = [⟨lo, hi, z⟩] :=
    fun z => integerRunsI_coefficient_const env hlt (.constant z)
  have c' : ∀ z : ℤ, integerRunsI env lo hi (.coefficient (.constant z)) = [⟨lo, hi, z⟩] := c
  unfold betaDimI betaDimInt
  simp only
  have h2 := fun k => integerRunsI_mul_const env hlt _ _ _ _ (c 2) (f k)
  have := integerRunsI_add_const env hlt _ _ _ _ (c 5)
    (integerRunsI_add_const env hlt _ _ _ _ (h2 3)
      (integerRunsI_add_const env hlt _ _ _ _ (integerRunsI_neg_const env lo hi _ _ (f 1))
        (integerRunsI_add_const env hlt _ _ _ _
          (integerRunsI_neg_const env lo hi _ _ (h2 2))
          (integerRunsI_add_const env hlt _ _ _ _ (f 0)
            (integerRunsI_add_const env hlt _ _ _ _ (f 4)
              (integerRunsI_add_const env hlt _ _ _ _
                (integerRunsI_neg_const env lo hi _ _ (f 5))
                (integerRunsI_neg_const env lo hi _ _ (f 6))))))))
  convert this using 3
  simp only [show ((0 : Fin 7) : ℕ) = 0 from rfl, show ((1 : Fin 7) : ℕ) = 1 from rfl,
    show ((2 : Fin 7) : ℕ) = 2 from rfl, show ((3 : Fin 7) : ℕ) = 3 from rfl,
    show ((4 : Fin 7) : ℕ) = 4 from rfl, show ((5 : Fin 7) : ℕ) = 5 from rfl,
    show ((6 : Fin 7) : ℕ) = 6 from rfl]
  ring

theorem betaDimGuard_const (S : BetaScheme) (env : List ℤ) {lo hi : Pt} (hlt : lo.lt hi = true)
    (fl : List ℤ) (hfl : betaFloors S env lo hi = some fl) (d : ℕ) :
    guardRunsI env lo hi (betaDimGuard S d) = [⟨lo, hi, betaDimFlag (betaDimInt fl) d⟩] := by
  have hc := integerRunsI_coefficient_const env hlt (.constant (d : ℤ))
  have hd := betaDimI_const S env hlt fl hfl
  unfold betaDimGuard betaDimFlag
  have e1 := guardRunsI_integer_const env hlt _ _ _ _ false hc hd
  have e2 := guardRunsI_integer_const env hlt _ _ _ _ false hd hc
  have := guardRunsI_and_const env hlt _ _ _ _ e1 e2
  convert this using 3
  rfl

/-! ### Selection -/

theorem betaZeroE_compile (D : ℕ) (env : List ℤ) (lo hi : Pt) :
    compileAtI D env lo hi betaZeroE = some (single lo hi ((0 : ℤ), (0 : ℤ))) := by
  simp [betaZeroE, compileAtI, cD, Nat.mod_one]

theorem betaSelect_const {α : Type} (g : α → Guard) (f : α → GExpr) (b : α → Bool) (D : ℕ)
    (env : List ℤ) (lo hi : Pt) :
    ∀ (L : List α), (∀ x ∈ L, guardRunsI env lo hi (g x) = [⟨lo, hi, b x⟩]) →
      compileAtI D env lo hi (betaSelect g f L) =
        match L.find? b with
        | some x => compileAtI D env lo hi (f x)
        | none => some (single lo hi ((0 : ℤ), (0 : ℤ)))
  | [], _ => by simpa [betaSelect] using betaZeroE_compile D env lo hi
  | x :: xs, hg => by
    rw [betaSelect, compileAtI_choose_const D env lo hi _ _ _ (b x) (hg x List.mem_cons_self)]
    rw [betaSelect_const g f b D env lo hi xs (fun y hy => hg y (List.mem_cons_of_mem _ hy))]
    cases hbx : b x <;> simp [hbx]

/-- Indices `(i, j, k)` of the selected type in `betaDims × betaCutOrders × betaPlusOrders`. -/
def betaSelIdx3 (fl : List ℤ) (fs : List Bool) : Option (ℕ × ℕ × ℕ) :=
  match firstIdx (betaDimFlag (betaDimInt fl)) betaDims with
  | none => none
  | some i =>
    match firstIdx (betaCutChain fs) betaCutOrders with
    | none => none
    | some j =>
      match firstIdx (betaPlusChain fs) betaPlusOrders with
      | none => none
      | some k => some (i, j, k)

theorem betaTypeTree_const (S : BetaScheme) (leaf : ℕ → List (Fin 4) → List (Fin 3) → GExpr)
    (D : ℕ) (env : List ℤ) {lo hi : Pt} (hlt : lo.lt hi = true) (fl : List ℤ) (fs : List Bool)
    (hfl : betaFloors S env lo hi = some fl) (hfs : betaFlagsOf S env lo hi = some fs) :
    compileAtI D env lo hi (betaTypeTree S leaf) =
      match betaSelIdx3 fl fs with
      | some (i, j, k) => compileAtI D env lo hi
          (leaf (betaDims.getD i 0) (betaCutOrders.getD j []) (betaPlusOrders.getD k []))
      | none => some (single lo hi ((0 : ℤ), (0 : ℤ))) := by
  unfold betaTypeTree
  rw [betaSelect_const _ _ (betaDimFlag (betaDimInt fl)) D env lo hi betaDims
    (fun d _ => betaDimGuard_const S env hlt fl hfl d)]
  rw [find?_eq_firstIdx _ betaDims 0]
  unfold betaSelIdx3
  cases hi1 : firstIdx (betaDimFlag (betaDimInt fl)) betaDims with
  | none => simp
  | some i =>
    simp only [Option.map_some]
    rw [betaSelect_const _ _ (betaCutChain fs) D env lo hi betaCutOrders
      (fun π hπ => betaCutGuard_const S env hlt fs hfs π hπ)]
    rw [find?_eq_firstIdx _ betaCutOrders []]
    cases hj1 : firstIdx (betaCutChain fs) betaCutOrders with
    | none => simp
    | some j =>
      simp only [Option.map_some]
      rw [betaSelect_const _ _ (betaPlusChain fs) D env lo hi betaPlusOrders
        (fun σ hσ => betaPlusGuard_const S env hlt fs hfs σ hσ)]
      rw [find?_eq_firstIdx _ betaPlusOrders []]
      cases hk1 : firstIdx (betaPlusChain fs) betaPlusOrders with
      | none => simp
      | some k => simp

end

end CatalanCore.Uniform.Content.Generic.UR
