module

public import CatalanCore.Uniform.Decay.Machine.Cluster
public import CatalanCore.Uniform.Decay.Machine.Period.Legs

@[expose] public section

/-!# DF05 restated: legs, tube pieces and the computed route check (PERIOD-SPEC §3.5, §10.12.4, §10.13.3)

A leg is cut at both ends (`tStart`, `tStar`) where the end charts take over; the part between is
partitioned by the stepping rule (each step is a fixed fraction, 1/8, of the local clearance from the
cluster cover of `W`); each piece carries a `RootCover.check` and the tracked root's disc. A piece whose
check fails rejects the leg. Soundness (T11) never uses how the partition was chosen.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormComplexExpr)
open CatalanCore.Uniform.Decay.Machine.Eval

/-- A tube piece of a leg: the leg parameter interval `[t₀, t₁]` (rational) and the tracked disc (D052). -/
structure TubePiece where
  t₀ : ℚ
  t₁ : ℚ
  disc : FBall

def fballEq (a b : FBall) : Bool := decide (a.re = b.re ∧ a.im = b.im ∧ a.rad = b.rad)

/-- The leg velocity as a ball. -/
def LegSpec.velocityBall {n : ℕ} (S : ℕ) (l : LegSpec n) (xs : Fin n → FBall) : FBall :=
  match l.shape with
  | .ray => l.finish.evalBall S xs
  | _ => FBall.sub (l.finish.evalBall S xs) (l.start.evalBall S xs)

/-- The leg point at the rational parameter `t`, as a ball over the box. -/
def LegSpec.pointBall {n : ℕ} (S : ℕ) (l : LegSpec n) (xs : Fin n → FBall) (t : ℚ) : FBall :=
  FBall.add (l.start.evalBall S xs) (FBall.mul S (FBall.ofFrac S t.num t.den) (l.velocityBall S xs))

/-- The leg point over the parameter interval `[t₀, t₁]` and the box. -/
def LegSpec.pieceBall {n : ℕ} (S : ℕ) (l : LegSpec n) (xs : Fin n → FBall) (t₀ t₁ : ℚ) : FBall :=
  let c := l.pointBall S xs ((t₀ + t₁) / 2)
  let v := l.velocityBall S xs
  ⟨c.re, c.im, c.rad + ⌈((t₁ - t₀) / 2) * ((v.l1 + v.rad : ℕ) : ℚ)⌉₊⟩

/-- Upper bound of `|velocity|` in units `1/S`, at least `1`. -/
def LegSpec.velocityUpper {n : ℕ} (S : ℕ) (l : LegSpec n) (xs : Fin n → FBall) : ℕ :=
  max 1 ((l.velocityBall S xs).l1 + (l.velocityBall S xs).rad)

/-- The chart radius at an end (§10.13.3): half the distance from the end's own cluster disc to every other
cluster disc; `none` if the end lies in no cluster disc (a regular end, no chart). Units `1/S`. -/
def chartRadius (cs : List Cluster) (endB : FBall) : Option ℕ :=
  match cs.find? fun cl => fballSubset endB cl.disc with
  | none => none
  | some o =>
    some (((cs.filter fun cl => !fballEq cl.disc o.disc).map fun cl =>
      (max (o.disc.re - cl.disc.re).natAbs (o.disc.im - cl.disc.im).natAbs) - o.disc.rad -
        cl.disc.rad).foldl min (10 ^ 30) / 2)

/-- The nodes `t_0 < … < t_N = tStar`: `t_{j+1} = min tStar (t_j + g(z(t_j)) / (8 L))`, `L` an upper bound of
`|z₁ - z₀|`. Structural on the derived fuel `Nmax` (§10.12.4): never reached before the end. -/
def stepNodes {n : ℕ} (S : ℕ) (cs : List Cluster) (xs : Fin n → FBall) (l : LegSpec n)
    (tStar : ℚ) : ℕ → ℚ → List ℚ
  | 0, t => [t, tStar]
  | f + 1, t =>
    if tStar ≤ t then [t] else
      let g : ℚ := (clearance S cs (l.pointBall S xs t) : ℚ) / (S : ℚ)
      let L : ℚ := ((l.velocityUpper S xs : ℕ) : ℚ) / (S : ℚ)
      t :: stepNodes S cs xs l tStar f (min tStar (t + g / (8 * L)))

/-- The tube bounds `(tStart, tStar)` of a leg (two cuts, §10.13.3). A chord that ends at a marked place is
cut at the chart radius; a ray runs to `2 R_C + 2|z₀|`; `none` if a bound is undefined. -/
def legTubeBounds {n : ℕ} (S : ℕ) (cs : List Cluster) (RC : ℕ) (xs : Fin n → FBall) (l : LegSpec n) :
    Option (ℚ × ℚ) :=
  let L : ℚ := ((l.velocityUpper S xs : ℕ) : ℚ) / (S : ℚ)
  let s := l.start.evalBall S xs
  match l.shape with
  | .ray =>
    some (0, ((2 * RC + 2 * (s.l1 + s.rad) : ℕ) : ℚ) / (S : ℚ) / ((((l.velocityBall S xs).l1 +
      (l.velocityBall S xs).rad : ℕ) : ℚ) / (S : ℚ)))
  | _ =>
    let ts : ℚ := match chartRadius cs s with | some r => ((r : ℕ) : ℚ) / (S : ℚ) / L | none => 0
    let te : ℚ := match chartRadius cs (l.finish.evalBall S xs) with
      | some r => 1 - ((r : ℕ) : ℚ) / (S : ℚ) / L | none => 1
    some (ts, te)

/-- The unique cover disc that may contain the tracked root: it meets the previous disc, every other
disc is separated from it. -/
def meetsUnique {m : ℕ} (prev : FBall) (rc : RootCover m) : Option (Fin m) :=
  match (List.finRange m).filter fun i => !fballSep prev (rc.discs i) with
  | [i] => some i
  | _ => none

/-- The tracked root's disc on the first piece: the unique cover disc meeting the previous disc, or the disc
the place selector denotes. -/
def pickDisc {n m : ℕ} (S : ℕ) (P : CurvePoly n) (z0 : ClosedFormComplexExpr n) (xs : Fin n → FBall)
    (init : FBall ⊕ PlaceSelector n) (rc : RootCover m) : Option (Fin m) :=
  match init with
  | .inl prev => meetsUnique prev rc
  | .inr sel => sel.matchDisc S P z0 xs rc

/-- The pieces between consecutive nodes: on each, `RootCover.check` over (box × piece), and the tracked
root's disc is the unique cover disc meeting the previous disc. A failing piece rejects the leg. -/

def trackPieces {n : ℕ} (S : ℕ) (st : Settings) (P : CurvePoly n) (xs : Fin n → FBall)
    (l : LegSpec n) : List ℚ → FBall ⊕ PlaceSelector n → Option (List TubePiece × FBall)
  | t₀ :: (ts@(t₁ :: _)), prev =>
    let Z := l.pieceBall S xs t₀ t₁
    let rc := RootCover.generate S st P xs Z
    if rc.check S P xs Z then
      match pickDisc S P l.start xs prev rc with
      | none => none
      | some i =>
        match trackPieces S st P xs l ts (.inl (rc.discs i)) with
        | none => none
        | some (ps, e) => some (⟨t₀, t₁, rc.discs i⟩ :: ps, e)
    else none
  | _, prev => some ([], match prev with | .inl d => d | .inr _ => FBall.zero)

/-- Tracking one leg (D053, restated by §10.12.4): deterministic, no fuel field, no bisection. `none` when
the segment meets a cluster disc (`gFloor = 0`: the canonical route then uses an excursion leg). -/
def trackLeg {n : ℕ} (S : ℕ) (st : Settings) (P : CurvePoly n) (xs : Fin n → FBall)
    (cs : List Cluster) (RC : ℕ) (l : LegSpec n) (startDisc : FBall ⊕ PlaceSelector n) :
    Option (List TubePiece × FBall) :=
  match legTubeBounds S cs RC xs l with
  | none => none
  | some (ts, te) =>
    let gFloor := clearance S cs (l.pieceBall S xs ts te)
    if gFloor = 0 then none else
      let L : ℚ := ((l.velocityUpper S xs : ℕ) : ℚ) / (S : ℚ)
      let Nmax : ℕ := ⌈8 * L / ((gFloor : ℚ) / (S : ℚ))⌉₊ + 1
      trackPieces S st P xs l (stepNodes S cs xs l te Nmax ts) startDisc

section
variable {n : ℕ} {S : ℕ}

theorem Leg.point_sub (l : Leg) (t u : ℝ) : l.point t - l.point u = ((t : ℂ) - u) * l.velocity := by
  unfold Leg.point Leg.velocity
  cases l.shape <;> simp <;> ring

theorem LegSpec.velocityBall_sound (hS : 0 < S) (l : LegSpec n) {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) : (l.velocityBall S xs).Contains S (l.at x).velocity := by
  unfold LegSpec.velocityBall Leg.velocity LegSpec.at
  cases l.shape
  · exact FBall.sub_sound (cexprEvalBall_sound hS hxs l.finish) (cexprEvalBall_sound hS hxs l.start)
  · exact cexprEvalBall_sound hS hxs l.finish
  · exact FBall.sub_sound (cexprEvalBall_sound hS hxs l.finish) (cexprEvalBall_sound hS hxs l.start)

theorem LegSpec.pointBall_sound (hS : 0 < S) (l : LegSpec n) {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) (t : ℚ) :
    (l.pointBall S xs t).Contains S ((l.at x).point (t : ℝ)) := by
  unfold LegSpec.pointBall
  have h := FBall.add_sound (cexprEvalBall_sound hS hxs l.start)
    (FBall.mul_sound hS (ofFrac_rat_sound hS t) (l.velocityBall_sound hS hxs))
  have e : (l.at x).point (t : ℝ) = cpt x l.start + (t : ℂ) * (l.at x).velocity := by
    have := Leg.point_sub (l.at x) (t : ℝ) 0
    have h0 : (l.at x).point 0 = cpt x l.start := by
      unfold Leg.point LegSpec.at; cases l.shape <;> simp
    rw [h0] at this
    simp only [Complex.ofReal_zero, sub_zero] at this
    rw [Complex.ofReal_ratCast] at this
    rw [← this]; ring
  rw [e]; exact h

theorem LegSpec.pieceBall_sound (hS : 0 < S) (l : LegSpec n) {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) (t₀ t₁ : ℚ) {t : ℝ} (ht : t ∈ Set.Icc (t₀ : ℝ) t₁) :
    (l.pieceBall S xs t₀ t₁).Contains S ((l.at x).point t) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold LegSpec.pieceBall
  dsimp only
  set c := l.pointBall S xs ((t₀ + t₁) / 2) with hc
  set v := l.velocityBall S xs with hv
  have hcc := l.pointBall_sound hS hxs ((t₀ + t₁) / 2)
  have hvv := l.velocityBall_sound hS hxs
  rw [← hc] at hcc
  rw [← hv] at hvv
  unfold FBall.Contains at hcc ⊢
  have e : (l.at x).point t - FBall.cen S ⟨c.re, c.im, c.rad + ⌈((t₁ - t₀) / 2) * ((v.l1 + v.rad : ℕ) : ℚ)⌉₊⟩ =
      ((l.at x).point t - (l.at x).point (((t₀ + t₁) / 2 : ℚ) : ℝ)) +
        ((l.at x).point (((t₀ + t₁) / 2 : ℚ) : ℝ) - c.cen S) := by
    simp only [FBall.cen]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [Leg.point_sub, norm_mul]
  have hvn := norm_le_l1_add hS hvv
  have hd : ‖((t : ℂ) - (((((t₀ + t₁) / 2 : ℚ)) : ℝ) : ℂ))‖ ≤ (((t₁ - t₀) / 2 : ℚ) : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨h1, h2⟩ := ht
    push_cast
    constructor <;> linarith
  have hceil : (((t₁ - t₀) / 2 : ℚ) : ℝ) * (((v.l1 + v.rad : ℕ) : ℝ) / S) ≤
      ((⌈((t₁ - t₀) / 2) * ((v.l1 + v.rad : ℕ) : ℚ)⌉₊ : ℕ) : ℝ) / S := by
    have h1 : ((((t₁ - t₀) / 2) * ((v.l1 + v.rad : ℕ) : ℚ) : ℚ) : ℝ) ≤
        ((⌈((t₁ - t₀) / 2) * ((v.l1 + v.rad : ℕ) : ℚ)⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_ceil _
    push_cast at h1 ⊢
    rw [← mul_div_assoc]
    gcongr
  have h01 : (0 : ℝ) ≤ (((t₁ - t₀) / 2 : ℚ) : ℝ) := by
    obtain ⟨h1, h2⟩ := ht
    push_cast; linarith
  have h3 : ‖(t : ℂ) - ((((t₀ + t₁) / 2 : ℚ) : ℝ) : ℂ)‖ * ‖(l.at x).velocity‖ ≤
      (((t₁ - t₀) / 2 : ℚ) : ℝ) * (((v.l1 + v.rad : ℕ) : ℝ) / S) :=
    mul_le_mul hd hvn (norm_nonneg _) h01
  have hcc' : ‖(l.at x).point (((t₀ + t₁) / 2 : ℚ) : ℝ) - FBall.cen S c‖ ≤ (c.rad : ℝ) / S := hcc
  refine (add_le_add h3 hcc').trans ?_
  show _ ≤ (((c.rad + ⌈((t₁ - t₀) / 2) * ((v.l1 + v.rad : ℕ) : ℚ)⌉₊ : ℕ) : ℝ)) / S
  have e2 : (((c.rad + ⌈((t₁ - t₀) / 2) * ((v.l1 + v.rad : ℕ) : ℚ)⌉₊ : ℕ) : ℝ)) / S =
      (c.rad : ℝ) / S + ((⌈((t₁ - t₀) / 2) * ((v.l1 + v.rad : ℕ) : ℚ)⌉₊ : ℕ) : ℝ) / S := by
    rw [Nat.cast_add, add_div]
  rw [e2]
  linarith [hceil]


/-! ### The node list and the pieces -/

/-- The nodes are weakly increasing. -/
def NodesOk : List ℚ → Prop
  | [] => True
  | [_] => True
  | a :: b :: r => a ≤ b ∧ NodesOk (b :: r)

theorem stepNodes_head {n : ℕ} (S : ℕ) (cs : List Cluster) (xs : Fin n → FBall) (l : LegSpec n)
    (tStar : ℚ) (f : ℕ) (t : ℚ) : ∃ r, stepNodes S cs xs l tStar f t = t :: r := by
  cases f with
  | zero => exact ⟨[tStar], rfl⟩
  | succ f =>
    unfold stepNodes
    split_ifs
    · exact ⟨[], rfl⟩
    · exact ⟨_, rfl⟩

theorem stepNodes_ok {n : ℕ} (S : ℕ) (cs : List Cluster) (xs : Fin n → FBall) (l : LegSpec n)
    (tStar : ℚ) : ∀ (f : ℕ) (t : ℚ), (t ≤ tStar ∨ 0 < f) →
      NodesOk (stepNodes S cs xs l tStar f t) := by
  intro f
  induction f with
  | zero =>
    intro t h
    rcases h with h | h
    · exact ⟨h, trivial⟩
    · exact absurd h (lt_irrefl 0)
  | succ f ih =>
    intro t _
    unfold stepNodes
    split_ifs with h
    · trivial
    · dsimp only
      set t' : ℚ := min tStar (t + ((clearance S cs (l.pointBall S xs t) : ℕ) : ℚ) / (S : ℚ) /
        (8 * (((l.velocityUpper S xs : ℕ) : ℚ) / (S : ℚ)))) with ht'
      obtain ⟨r, hr⟩ := stepNodes_head S cs xs l tStar f t'
      have hle : t ≤ t' := by
        refine le_min (not_le.1 h).le ?_
        have : (0 : ℚ) ≤ ((clearance S cs (l.pointBall S xs t) : ℕ) : ℚ) / (S : ℚ) /
            (8 * (((l.velocityUpper S xs : ℕ) : ℚ) / (S : ℚ))) := by positivity
        linarith
      have := ih t' (Or.inl (min_le_left _ _))
      rw [hr] at this ⊢
      exact ⟨hle, this⟩

theorem trackPieces_nil {n S : ℕ} {st : Settings} {P : CurvePoly n} {xs : Fin n → FBall}
    {l : LegSpec n} {t : ℚ} {prev : FBall ⊕ PlaceSelector n} {tubes : List TubePiece} {e : FBall}
    (h : trackPieces S st P xs l [t] prev = some (tubes, e)) : tubes = [] := by
  unfold trackPieces at h
  simp at h
  exact h.1

theorem trackPieces_cons {n S : ℕ} {st : Settings} {P : CurvePoly n} {xs : Fin n → FBall}
    {l : LegSpec n} {t₀ t₁ : ℚ} {rest : List ℚ} {prev : FBall ⊕ PlaceSelector n}
    {tubes : List TubePiece} {e : FBall}
    (h : trackPieces S st P xs l (t₀ :: t₁ :: rest) prev = some (tubes, e)) :
    ∃ (i : Fin P.deg) (ps : List TubePiece) (e' : FBall),
      e = e' ∧
      (RootCover.generate S st P xs (l.pieceBall S xs t₀ t₁)).check S P xs (l.pieceBall S xs t₀ t₁) = true ∧
      pickDisc S P l.start xs prev (RootCover.generate S st P xs (l.pieceBall S xs t₀ t₁)) = some i ∧
      trackPieces S st P xs l (t₁ :: rest)
        (.inl ((RootCover.generate S st P xs (l.pieceBall S xs t₀ t₁)).discs i)) = some (ps, e') ∧
      tubes = ⟨t₀, t₁, (RootCover.generate S st P xs (l.pieceBall S xs t₀ t₁)).discs i⟩ :: ps := by
  unfold trackPieces at h
  dsimp only at h
  by_cases hc : (RootCover.generate S st P xs (l.pieceBall S xs t₀ t₁)).check S P xs
      (l.pieceBall S xs t₀ t₁) = true
  · rw [if_pos hc] at h
    rcases hp : pickDisc S P l.start xs prev (RootCover.generate S st P xs (l.pieceBall S xs t₀ t₁)) with _ | i
    · rw [hp] at h; simp at h
    · rw [hp] at h
      dsimp only at h
      rcases hq : trackPieces S st P xs l (t₁ :: rest)
          (.inl ((RootCover.generate S st P xs (l.pieceBall S xs t₀ t₁)).discs i)) with _ | ⟨ps, e'⟩
      · rw [hq] at h; simp at h
      · rw [hq] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        refine ⟨i, ps, e', h.2.symm, hc, ?_, ?_, ?_⟩ <;> first | exact hp | exact hq | rfl | exact h.1.symm
  · rw [if_neg hc] at h; simp at h

theorem meetsUnique_mem {m : ℕ} {S : ℕ} (hS : 0 < S) {prev : FBall} {rc : RootCover m} {i : Fin m}
    (h : meetsUnique prev rc = some i) {y : ℂ} (hy : prev.Contains S y) (j : Fin m)
    (hj : (rc.discs j).Contains S y) : j = i := by
  unfold meetsUnique at h
  have hmem : j ∈ (List.finRange m).filter fun i => !fballSep prev (rc.discs i) := by
    rw [List.mem_filter]
    refine ⟨List.mem_finRange j, ?_⟩
    simp only [Bool.not_eq_true']
    by_contra hne
    exact fballSep_not_both hS (by simpa using hne) hy hj
  split at h
  · rename_i i' hl
    rw [hl] at hmem
    simp at hmem
    simp at h
    rw [hmem, h]
  · simp at h

theorem piece_root {n S : ℕ} (hS : 0 < S) {P : CurvePoly n} {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) {l : LegSpec n} {t₀ t₁ : ℚ} {rc : RootCover P.deg}
    (hchk : rc.check S P xs (l.pieceBall S xs t₀ t₁) = true) (i : Fin P.deg) :
    ∃ r : ℝ → ℂ, ContinuousOn r (Set.Icc (t₀ : ℝ) t₁) ∧ ∀ t ∈ Set.Icc (t₀ : ℝ) t₁,
      ((l.at x).point t ∈ P.base x ∧ (rc.discs i).Contains S (r t) ∧
        P.eval x ((l.at x).point t) (r t) = 0 ∧
        ∀ y, (rc.discs i).Contains S y → P.eval x ((l.at x).point t) y = 0 → y = r t) := by
  have hper : krawczykDisc S P xs (l.pieceBall S xs t₀ t₁) (rc.discs i) = true := by
    unfold RootCover.check at hchk
    simp only [Bool.and_eq_true] at hchk
    exact List.all_eq_true.1 hchk.1.2 i (List.mem_finRange i)
  obtain ⟨C, hC⟩ := krawczykDisc_data hS hper
  have key : ∀ t : ℝ, ∃ r : ℂ, t ∈ Set.Icc (t₀ : ℝ) t₁ →
      ((l.at x).point t ∈ P.base x ∧ (rc.discs i).Contains S r ∧ P.eval x ((l.at x).point t) r = 0 ∧
        (∀ y, (rc.discs i).Contains S y → P.eval x ((l.at x).point t) y = 0 → y = r) ∧
        ∀ y, (rc.discs i).Contains S y → ‖y - r‖ ≤ ‖P.eval x ((l.at x).point t) y‖ * C) := by
    intro t
    by_cases ht : t ∈ Set.Icc (t₀ : ℝ) t₁
    · have hZ := l.pieceBall_sound hS hxs t₀ t₁ ht
      obtain ⟨r, hrD, hr0, hu, -, hb⟩ := hC hxs hZ
      obtain ⟨hbase, -, -⟩ := RootCover.check_sound hS hxs hZ hchk
      exact ⟨r, fun _ => ⟨hbase, hrD, hr0, hu, hb⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose r hr using key
  refine ⟨r, ?_, fun t ht => ?_⟩
  · refine root_continuousOn (F := fun t y => P.eval x ((l.at x).point t) y) (P := fun y => (rc.discs i).Contains S y)
      (C := C) ?_ (fun t ht => (hr t ht).2.2.1) (fun t ht => (hr t ht).2.1) (fun t ht y hy => (hr t ht).2.2.2.2 y hy)
    intro y
    have hcz : Continuous (fun z : ℂ => P.eval x z y) :=
      continuous_iff_continuousAt.2 fun z => (CurvePoly.hasDerivAt_eval_z P x z y).continuousAt
    exact (hcz.comp (Leg.continuous_point (l.at x))).continuousOn
  · obtain ⟨h1, h2, h3, h4, -⟩ := hr t ht
    exact ⟨h1, h2, h3, h4⟩


theorem trackPieces_nil0 {n S : ℕ} {st : Settings} {P : CurvePoly n} {xs : Fin n → FBall}
    {l : LegSpec n} {prev : FBall ⊕ PlaceSelector n} {tubes : List TubePiece} {e : FBall}
    (h : trackPieces S st P xs l [] prev = some (tubes, e)) : tubes = [] := by
  unfold trackPieces at h
  simp at h
  exact h.1

theorem trackPieces_single_end {n S : ℕ} {st : Settings} {P : CurvePoly n} {xs : Fin n → FBall}
    {l : LegSpec n} {t : ℚ} {d : FBall} {tubes : List TubePiece} {e : FBall}
    (h : trackPieces S st P xs l [t] (.inl d) = some (tubes, e)) : tubes = [] ∧ e = d := by
  unfold trackPieces at h
  simp at h
  first
    | exact ⟨h.1, h.2.symm⟩
    | exact ⟨h.1, h.2⟩
    | exact ⟨h.1.symm, h.2.symm⟩
    | exact ⟨h.1.symm, h.2⟩

/-- Consecutive pieces share their end nodes. -/
def PiecesChain : List TubePiece → Prop
  | [] => True
  | [_] => True
  | p :: q :: r => p.t₁ = q.t₀ ∧ PiecesChain (q :: r)

/-- What the tracked pieces certify about a lift `y` on `[a, b]`: continuity, the sheet, the piece discs, the
per-piece uniqueness of the root in the disc (the hypothesis `huniq` of `pieceIntegral2?_sound`), the order
of the pieces, and that the pieces cover `[a, b]`. -/
def TrackRes {n : ℕ} (S : ℕ) (P : CurvePoly n) (x : Fin n → ℝ) (l : LegSpec n) (tubes : List TubePiece)
    (a b : ℚ) (y : ℝ → ℂ) : Prop :=
  ContinuousOn y (Set.Icc (a : ℝ) b) ∧
  (∀ t ∈ Set.Icc (a : ℝ) b, ((l.at x).point t, y t) ∈ P.sheets x) ∧
  (∀ pc ∈ tubes, ∀ t ∈ Set.Icc (pc.t₀ : ℝ) pc.t₁, pc.disc.Contains S (y t) ∧
      ∀ y', pc.disc.Contains S y' → P.eval x ((l.at x).point t) y' = 0 → y' = y t) ∧
  (∀ pc ∈ tubes, a ≤ pc.t₀ ∧ pc.t₀ ≤ pc.t₁ ∧ pc.t₁ ≤ b) ∧
  (∀ t ∈ Set.Icc (a : ℝ) b, ∃ pc ∈ tubes, t ∈ Set.Icc (pc.t₀ : ℝ) pc.t₁) ∧
  (∀ q ∈ tubes.head?, q.t₀ = a) ∧ (∀ q ∈ tubes.getLast?, q.t₁ = b) ∧ PiecesChain tubes

theorem TrackRes.single {n S : ℕ} {P : CurvePoly n} {x : Fin n → ℝ} {l : LegSpec n} {D : FBall}
    {t₀ t₁ : ℚ} (ht01 : t₀ ≤ t₁) {r : ℝ → ℂ} (hrc : ContinuousOn r (Set.Icc (t₀ : ℝ) t₁))
    (hrd : ∀ t ∈ Set.Icc (t₀ : ℝ) t₁, (l.at x).point t ∈ P.base x ∧ D.Contains S (r t) ∧
      P.eval x ((l.at x).point t) (r t) = 0 ∧
      ∀ y, D.Contains S y → P.eval x ((l.at x).point t) y = 0 → y = r t) :
    TrackRes S P x l [⟨t₀, t₁, D⟩] t₀ t₁ r := by
  refine ⟨hrc, fun t ht => ⟨(hrd t ht).1, (hrd t ht).2.2.1⟩, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro pc hpc t ht
    simp only [List.mem_singleton] at hpc
    subst hpc
    exact ⟨(hrd t ht).2.1, fun y hy h0 => (hrd t ht).2.2.2 y hy h0⟩
  · intro pc hpc
    simp only [List.mem_singleton] at hpc
    subst hpc
    exact ⟨le_rfl, ht01, le_rfl⟩
  · intro t ht
    exact ⟨⟨t₀, t₁, D⟩, List.mem_singleton_self _, ht⟩
  · intro q hq
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
    subst hq; rfl
  · intro q hq
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hq
    subst hq; rfl

theorem TrackRes.cons {n S : ℕ} {P : CurvePoly n} {x : Fin n → ℝ} {l : LegSpec n} {D : FBall}
    {t₀ t₁ b : ℚ} (ht01 : t₀ ≤ t₁) {r : ℝ → ℂ} (hrc : ContinuousOn r (Set.Icc (t₀ : ℝ) t₁))
    (hrd : ∀ t ∈ Set.Icc (t₀ : ℝ) t₁, (l.at x).point t ∈ P.base x ∧ D.Contains S (r t) ∧
      P.eval x ((l.at x).point t) (r t) = 0 ∧
      ∀ y, D.Contains S y → P.eval x ((l.at x).point t) y = 0 → y = r t)
    {ps : List TubePiece} (hps : ps ≠ []) {y' : ℝ → ℂ} (hy' : TrackRes S P x l ps t₁ b y')
    (hjoin : y' t₁ = r t₁) :
    ∃ y : ℝ → ℂ, y t₀ = r t₀ ∧ (t₁ : ℝ) ≤ b ∧ (∀ t : ℝ, (t₁ : ℝ) ≤ t → y t = y' t) ∧
      TrackRes S P x l (⟨t₀, t₁, D⟩ :: ps) t₀ b y := by
  obtain ⟨hc', hsh', hdisc', hmono', hcov', hhd', hlast', hch'⟩ := hy'
  obtain ⟨pc0, hpc0⟩ := List.exists_mem_of_ne_nil ps hps
  obtain ⟨p0, r0, hpsr⟩ : ∃ p r, ps = p :: r := by
    cases ps with
    | nil => exact absurd rfl hps
    | cons p r => exact ⟨p, r, rfl⟩
  have ht1bq : t₁ ≤ b := (hmono' pc0 hpc0).1.trans ((hmono' pc0 hpc0).2.1.trans (hmono' pc0 hpc0).2.2)
  have ht01R : (t₀ : ℝ) ≤ t₁ := by exact_mod_cast ht01
  have ht1b : (t₁ : ℝ) ≤ b := by exact_mod_cast ht1bq
  let y : ℝ → ℂ := fun t => if t ≤ (t₁ : ℝ) then r t else y' t
  have hyL : ∀ t, t ≤ (t₁ : ℝ) → y t = r t := fun t ht => if_pos ht
  have hyR : ∀ t, (t₁ : ℝ) ≤ t → y t = y' t := by
    intro t ht
    by_cases h1 : t ≤ (t₁ : ℝ)
    · have : t = t₁ := le_antisymm h1 ht
      subst this
      simp only [y, if_pos h1, hjoin]
    · simp only [y, if_neg h1]
  have hT1 : (t₁ : ℝ) ∈ Set.Icc (t₀ : ℝ) t₁ := ⟨ht01R, le_rfl⟩
  refine ⟨y, by rw [hyL _ ht01R], ht1b, hyR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have c1 : ContinuousOn y (Set.Icc (t₀ : ℝ) t₁) := hrc.congr fun t ht => hyL t ht.2
    have c2 : ContinuousOn y (Set.Icc (t₁ : ℝ) b) := hc'.congr fun t ht => hyR t ht.1
    rw [← Set.Icc_union_Icc_eq_Icc ht01R ht1b]
    exact c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc
  · intro t ht
    by_cases h1 : t ≤ (t₁ : ℝ)
    · rw [hyL t h1]; exact ⟨(hrd t ⟨ht.1, h1⟩).1, (hrd t ⟨ht.1, h1⟩).2.2.1⟩
    · have h2 : (t₁ : ℝ) ≤ t := (not_le.1 h1).le
      rw [hyR t h2]; exact hsh' t ⟨h2, ht.2⟩
  · intro pc hpc t ht
    rcases List.mem_cons.1 hpc with rfl | hpc'
    · rw [hyL t ht.2]
      exact ⟨(hrd t ht).2.1, fun y1 hy1 h0 => (hrd t ht).2.2.2 y1 hy1 h0⟩
    · have h0 : (t₁ : ℝ) ≤ pc.t₀ := by exact_mod_cast (hmono' pc hpc').1
      rw [hyR t (h0.trans ht.1)]
      exact hdisc' pc hpc' t ht
  · intro pc hpc
    rcases List.mem_cons.1 hpc with rfl | hpc'
    · exact ⟨le_rfl, ht01, ht1bq⟩
    · have := hmono' pc hpc'
      exact ⟨ht01.trans this.1, this.2.1, this.2.2⟩
  · intro t ht
    by_cases h1 : t ≤ (t₁ : ℝ)
    · exact ⟨⟨t₀, t₁, D⟩, List.mem_cons_self .., ht.1, h1⟩
    · obtain ⟨pc, hpc, hmem⟩ := hcov' t ⟨(not_le.1 h1).le, ht.2⟩
      exact ⟨pc, List.mem_cons_of_mem _ hpc, hmem⟩
  · intro q hq
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
    subst hq; rfl
  · intro q hq
    subst hpsr
    rw [List.getLast?_cons_cons] at hq
    exact hlast' q hq
  · subst hpsr
    exact ⟨(hhd' p0 rfl).symm, hch'⟩

/-- One piece followed by the tracked remainder. -/
theorem trackPieces_step {n S : ℕ} (hS : 0 < S) {P : CurvePoly n} {xs : Fin n → FBall}
    {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {l : LegSpec n} {t₀ t₁ b : ℚ}
    (hn01 : t₀ ≤ t₁) {rc : RootCover P.deg} (i : Fin P.deg) {ps : List TubePiece} {e' : FBall}
    (hchk : rc.check S P xs (l.pieceBall S xs t₀ t₁) = true)
    (hcase : (ps = [] ∧ e' = rc.discs i ∧ b = t₁) ∨
      (ps ≠ [] ∧ ∀ y₁ : ℂ, (rc.discs i).Contains S y₁ → P.eval x ((l.at x).point (t₁ : ℝ)) y₁ = 0 →
        ∃ y' : ℝ → ℂ, y' t₁ = y₁ ∧ TrackRes S P x l ps t₁ b y' ∧ e'.Contains S (y' b))) :
    ∀ y₀ : ℂ, (rc.discs i).Contains S y₀ → P.eval x ((l.at x).point (t₀ : ℝ)) y₀ = 0 →
      ∃ y : ℝ → ℂ, y t₀ = y₀ ∧ TrackRes S P x l (⟨t₀, t₁, rc.discs i⟩ :: ps) t₀ b y ∧
        e'.Contains S (y b) := by
  intro y₀ hy₀ hroot0
  obtain ⟨r, hrc, hrd⟩ := piece_root hS hxs (l := l) hchk i
  have ht01R : (t₀ : ℝ) ≤ t₁ := by exact_mod_cast hn01
  have hT0 : (t₀ : ℝ) ∈ Set.Icc (t₀ : ℝ) t₁ := ⟨le_rfl, ht01R⟩
  have hT1 : (t₁ : ℝ) ∈ Set.Icc (t₀ : ℝ) t₁ := ⟨ht01R, le_rfl⟩
  have hy0 : y₀ = r t₀ := (hrd t₀ hT0).2.2.2 y₀ hy₀ hroot0
  rcases hcase with ⟨hps0, hee, hbt⟩ | ⟨hne, htail⟩
  · subst hps0
    rw [hbt]
    refine ⟨r, hy0.symm, TrackRes.single hn01 hrc hrd, ?_⟩
    rw [hee]; exact (hrd t₁ hT1).2.1
  · obtain ⟨y', hy'a, hy', hend⟩ := htail (r t₁) (hrd t₁ hT1).2.1 (hrd t₁ hT1).2.2.1
    obtain ⟨y, hy0', ht1b, hyR, hres⟩ := TrackRes.cons hn01 hrc hrd hne hy' hy'a
    refine ⟨y, hy0'.trans hy0.symm, hres, ?_⟩
    rw [hyR b ht1b]; exact hend

theorem hinit_inl {n S : ℕ} (hS : 0 < S) {P : CurvePoly n} {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) {l : LegSpec n} {t₀ t₁ : ℚ} (hn01 : t₀ ≤ t₁) {d₀ : FBall}
    {y₀ : ℂ} (hy : d₀.Contains S y₀) (hroot : P.eval x ((l.at x).point (t₀ : ℝ)) y₀ = 0)
    {rc : RootCover P.deg} (hchk : rc.check S P xs (l.pieceBall S xs t₀ t₁) = true) {i : Fin P.deg}
    (hpick : pickDisc S P l.start xs (.inl d₀) rc = some i) : (rc.discs i).Contains S y₀ := by
  have hT0 : (t₀ : ℝ) ∈ Set.Icc (t₀ : ℝ) t₁ := ⟨le_rfl, by exact_mod_cast hn01⟩
  obtain ⟨-, -, hall⟩ := RootCover.check_sound hS hxs (l.pieceBall_sound hS hxs t₀ t₁ hT0) hchk
  obtain ⟨j, hj⟩ := hall y₀ hroot
  have hpick' : meetsUnique d₀ rc = some i := hpick
  have hji : j = i := meetsUnique_mem hS hpick' hy j hj
  subst hji
  exact hj

theorem LegSpec.point_zero {n : ℕ} (l : LegSpec n) (x : Fin n → ℝ) : (l.at x).point 0 = cpt x l.start := by
  unfold Leg.point LegSpec.at; cases l.shape <;> simp

/-- The general soundness of `trackPieces`: the start is described by a predicate `Pinit` on the root at the
first node, which the start disc (`.inl`) or the selector (`.inr`) must deliver. -/
theorem trackPieces_sound_gen {n S : ℕ} (hS : 0 < S) {st : Settings} {P : CurvePoly n}
    {xs : Fin n → FBall} {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {l : LegSpec n}
    :
    ∀ (Pinit : ℂ → Prop) (ts : List ℚ) (init : FBall ⊕ PlaceSelector n) (tubes : List TubePiece) (dEnd : FBall),
      NodesOk ts → trackPieces S st P xs l ts init = some (tubes, dEnd) →
      ∀ (a b : ℚ), tubes.head?.map TubePiece.t₀ = some a → tubes.getLast?.map TubePiece.t₁ = some b →
        (∀ (t₁ : ℚ) (rc : RootCover P.deg) (i : Fin P.deg), a ≤ t₁ →
          rc.check S P xs (l.pieceBall S xs a t₁) = true → pickDisc S P l.start xs init rc = some i →
          ∃ y₀, Pinit y₀ ∧ (rc.discs i).Contains S y₀ ∧ P.eval x ((l.at x).point (a : ℝ)) y₀ = 0) →
        ∃ y₀, Pinit y₀ ∧ ∃ y : ℝ → ℂ, y a = y₀ ∧ TrackRes S P x l tubes a b y ∧ dEnd.Contains S (y b)
  | Pinit, [], init, tubes, dEnd, hn, h, a, b, ha, hb, hinit => by
    have := trackPieces_nil0 h
    subst this
    simp at ha
  | Pinit, [t], init, tubes, dEnd, hn, h, a, b, ha, hb, hinit => by
    have := trackPieces_nil h
    subst this
    simp at ha
  | Pinit, t₀ :: t₁ :: rest, init, tubes, dEnd, hn, h, a, b, ha, hb, hinit => by
    obtain ⟨i, ps, e', hee, hchk, hpick, hrec, htub⟩ := trackPieces_cons h
    subst htub
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at ha
    subst ha
    obtain ⟨hn01, hnrest⟩ := hn
    set rc := RootCover.generate S st P xs (l.pieceBall S xs t₀ t₁) with hrcdef
    obtain ⟨y₀, hPy, hy0D, hroot0⟩ := hinit t₁ rc i hn01 hchk hpick
    refine ⟨y₀, hPy, ?_⟩
    rcases rest with _ | ⟨t₂, rest'⟩
    · obtain ⟨hps, hed⟩ := trackPieces_single_end hrec
      subst hps
      simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hb
      obtain ⟨y, hy0', hres, hend⟩ :=
        trackPieces_step hS hxs hn01 i hchk (Or.inl ⟨rfl, hed, hb.symm⟩) y₀ hy0D hroot0
      exact ⟨y, hy0', hres, by rw [hee]; exact hend⟩
    · obtain ⟨i', ps', e'', hee', hchk', hpick', hrec', htub'⟩ := trackPieces_cons hrec
      subst htub'
      have hb' : (⟨t₁, t₂, (RootCover.generate S st P xs (l.pieceBall S xs t₁ t₂)).discs i'⟩ ::
          ps').getLast?.map TubePiece.t₁ = some b := by
        simpa [List.getLast?_cons_cons] using hb
      have ht01R : (t₀ : ℝ) ≤ t₁ := by exact_mod_cast hn01
      have hhead : (⟨t₁, t₂, (RootCover.generate S st P xs (l.pieceBall S xs t₁ t₂)).discs i'⟩ ::
          ps').head?.map TubePiece.t₀ = some t₁ := by simp
      have htail : ∀ y₁ : ℂ, (rc.discs i).Contains S y₁ → P.eval x ((l.at x).point (t₁ : ℝ)) y₁ = 0 →
          ∃ y' : ℝ → ℂ, y' t₁ = y₁ ∧ TrackRes S P x l
            (⟨t₁, t₂, (RootCover.generate S st P xs (l.pieceBall S xs t₁ t₂)).discs i'⟩ :: ps') t₁ b y' ∧
            e'.Contains S (y' b) := by
        intro y₁ hy1 hroot1
        obtain ⟨y₂, hy2, y', hy'a, hres', hend'⟩ := trackPieces_sound_gen hS hxs (fun y => y = y₁)
          (t₁ :: t₂ :: rest') (.inl (rc.discs i)) _ e' hnrest hrec t₁ b hhead hb' (fun t₂'' rc' i' ht hc hp =>
            ⟨y₁, rfl, hinit_inl hS hxs ht hy1 hroot1 hc hp, hroot1⟩)
        exact ⟨y', by rw [hy'a, hy2], hres', hend'⟩
      obtain ⟨y, hy0', hres, hend⟩ := trackPieces_step hS hxs hn01 i hchk
        (Or.inr ⟨List.cons_ne_nil _ _, htail⟩) y₀ hy0D hroot0
      exact ⟨y, hy0', hres, by rw [hee]; exact hend⟩

theorem trackPieces_sound {n S : ℕ} (hS : 0 < S) {st : Settings} {P : CurvePoly n}
    {xs : Fin n → FBall} {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {l : LegSpec n}
    (ts : List ℚ) (d₀ : FBall) (y₀ : ℂ) (tubes : List TubePiece) (dEnd : FBall) (hn : NodesOk ts)
    (h : trackPieces S st P xs l ts (.inl d₀) = some (tubes, dEnd)) (hy : d₀.Contains S y₀)
    (a b : ℚ) (ha : tubes.head?.map TubePiece.t₀ = some a) (hb : tubes.getLast?.map TubePiece.t₁ = some b)
    (hroot : P.eval x ((l.at x).point (a : ℝ)) y₀ = 0) :
    ∃ y : ℝ → ℂ, y a = y₀ ∧ TrackRes S P x l tubes a b y ∧ dEnd.Contains S (y b) := by
  obtain ⟨y₁, hy1, y, hya, hres, hend⟩ := trackPieces_sound_gen hS hxs (fun y => y = y₀) ts (.inl d₀)
    tubes dEnd hn h a b ha hb (fun t₁ rc i ht hc hp => ⟨y₀, rfl, hinit_inl hS hxs ht hy hroot hc hp, hroot⟩)
  exact ⟨y, by rw [hya, hy1], hres, hend⟩

/-- The selector start: the first piece's disc is the one the selector denotes, and that root is the only root
the selector denotes at the start point. -/
theorem trackPieces_sound_inr {n S : ℕ} (hS : 0 < S) {st : Settings} {P : CurvePoly n}
    {xs : Fin n → FBall} {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {l : LegSpec n}
    (sel : PlaceSelector n) (ts : List ℚ) (tubes : List TubePiece) (dEnd : FBall) (hn : NodesOk ts)
    (h : trackPieces S st P xs l ts (.inr sel) = some (tubes, dEnd))
    (a b : ℚ) (ha : tubes.head?.map TubePiece.t₀ = some a) (hb : tubes.getLast?.map TubePiece.t₁ = some b)
    (hz : (l.at x).point (a : ℝ) = cpt x l.start) :
    ∃ y₀, (sel.IsRootAt P x ((l.at x).point (a : ℝ)) y₀ ∧
        ∀ y₂, sel.IsRootAt P x ((l.at x).point (a : ℝ)) y₂ → y₂ = y₀) ∧
      ∃ y : ℝ → ℂ, y a = y₀ ∧ TrackRes S P x l tubes a b y ∧ dEnd.Contains S (y b) := by
  refine trackPieces_sound_gen hS hxs (fun y => sel.IsRootAt P x ((l.at x).point (a : ℝ)) y ∧
    ∀ y₂, sel.IsRootAt P x ((l.at x).point (a : ℝ)) y₂ → y₂ = y) ts
    (.inr sel) tubes dEnd hn h a b ha hb (fun t₁ rc i ht hc hp => ?_)
  have hT0 : (a : ℝ) ∈ Set.Icc (a : ℝ) t₁ := ⟨le_rfl, by exact_mod_cast ht⟩
  have hpick' : sel.matchDisc S P l.start xs rc = some i := hp
  obtain ⟨y₀, hy0D, hroot⟩ := PlaceSelector.matchDisc_sound hS hxs
    (l.pieceBall_sound hS hxs a t₁ hT0) hz hc hpick'
  have huq := PlaceSelector.isRootAt_unique hS hxs (l.pieceBall_sound hS hxs a t₁ hT0) hz hc hpick'
  exact ⟨y₀, ⟨hroot, fun y₂ h2 => huq y₂ y₀ h2 hroot⟩, hy0D, PlaceSelector.IsRootAt.eval_eq_zero hroot⟩

theorem trackLeg_unfold {n S : ℕ} {st : Settings} {P : CurvePoly n} {xs : Fin n → FBall}
    {cs : List Cluster} {RC : ℕ} {l : LegSpec n} {init : FBall ⊕ PlaceSelector n} {dEnd : FBall}
    {tubes : List TubePiece} (h : trackLeg S st P xs cs RC l init = some (tubes, dEnd)) :
    ∃ ts : List ℚ, NodesOk ts ∧ trackPieces S st P xs l ts init = some (tubes, dEnd) := by
  unfold trackLeg at h
  rcases hlt : legTubeBounds S cs RC xs l with _ | ⟨ts, te⟩
  · rw [hlt] at h; simp at h
  · rw [hlt] at h
    dsimp only at h
    split_ifs at h with hg
    exact ⟨_, stepNodes_ok S cs xs l te
      (⌈8 * (((l.velocityUpper S xs : ℕ) : ℚ) / (S : ℚ)) /
        (((clearance S cs (l.pieceBall S xs ts te) : ℕ) : ℚ) / (S : ℚ))⌉₊ + 1) ts
        (Or.inr (Nat.succ_pos _)), h⟩

/-- A tracked leg from a disc: the lift, per-piece uniqueness, cover, and the end disc holds the end value. -/
theorem trackLeg_sound_inl {n S : ℕ} (hS : 0 < S) {st : Settings} {P : CurvePoly n}
    {xs : Fin n → FBall} {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {cs : List Cluster}
    {RC : ℕ} {l : LegSpec n} {d₀ : FBall} {dEnd : FBall} {tubes : List TubePiece}
    (h : trackLeg S st P xs cs RC l (.inl d₀) = some (tubes, dEnd)) {y₀ : ℂ} (hy₀ : d₀.Contains S y₀)
    {a b : ℚ} (ha : tubes.head?.map TubePiece.t₀ = some a) (hb : tubes.getLast?.map TubePiece.t₁ = some b)
    (hroot : P.eval x ((l.at x).point a) y₀ = 0) :
    ∃ y : ℝ → ℂ, y a = y₀ ∧ TrackRes S P x l tubes a b y ∧ dEnd.Contains S (y b) := by
  obtain ⟨ts, hok, hp⟩ := trackLeg_unfold h
  exact trackPieces_sound hS hxs ts d₀ y₀ tubes dEnd hok hp hy₀ a b ha hb hroot

/-- A tracked leg from a selector (its start point is the leg start). -/
theorem trackLeg_sound_inr {n S : ℕ} (hS : 0 < S) {st : Settings} {P : CurvePoly n}
    {xs : Fin n → FBall} {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {cs : List Cluster}
    {RC : ℕ} {l : LegSpec n} {sel : PlaceSelector n} {dEnd : FBall} {tubes : List TubePiece}
    (h : trackLeg S st P xs cs RC l (.inr sel) = some (tubes, dEnd))
    {a b : ℚ} (ha : tubes.head?.map TubePiece.t₀ = some a) (hb : tubes.getLast?.map TubePiece.t₁ = some b)
    (hz : (l.at x).point (a : ℝ) = cpt x l.start) :
    ∃ y₀, (sel.IsRootAt P x ((l.at x).point (a : ℝ)) y₀ ∧
        ∀ y₂, sel.IsRootAt P x ((l.at x).point (a : ℝ)) y₂ → y₂ = y₀) ∧
      ∃ y : ℝ → ℂ, y a = y₀ ∧ TrackRes S P x l tubes a b y ∧ dEnd.Contains S (y b) := by
  obtain ⟨ts, hok, hp⟩ := trackLeg_unfold h
  exact trackPieces_sound_inr hS hxs sel ts tubes dEnd hok hp a b ha hb hz

end

/-- T11 (the tubes cover `[tStart, tStar]` only; the tail is the chart's, T8): every point of the tube part
lies in the base, and the lift through the start disc stays in the pieces' discs. -/
theorem trackLeg_sound {n : ℕ} {S : ℕ} (hS : 0 < S) {st : Settings} {P : CurvePoly n}
    {xs : Fin n → FBall} {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {cs : List Cluster}
    {RC : ℕ} {l : LegSpec n} {d₀ : FBall} {dEnd : FBall} {tubes : List TubePiece}
    (h : trackLeg S st P xs cs RC l (.inl d₀) = some (tubes, dEnd)) {y₀ : ℂ} (hy₀ : d₀.Contains S y₀)
    {a b : ℚ} (ha : tubes.head?.map TubePiece.t₀ = some a) (hb : tubes.getLast?.map TubePiece.t₁ = some b)
    (hroot : P.eval x ((l.at x).point a) y₀ = 0) :
    (∀ t ∈ Set.Icc (a : ℝ) b, (l.at x).point t ∈ P.base x) ∧
    ∃ y : ℝ → ℂ, ContinuousOn y (Set.Icc (a : ℝ) b) ∧ y a = y₀ ∧
      (∀ t ∈ Set.Icc (a : ℝ) b, ((l.at x).point t, y t) ∈ P.sheets x) ∧
      ∀ pc ∈ tubes, ∀ t ∈ Set.Icc (pc.t₀ : ℝ) pc.t₁, pc.disc.Contains S (y t) := by
  obtain ⟨y, hya, hres, -⟩ := trackLeg_sound_inl hS hxs h hy₀ ha hb hroot
  exact ⟨fun t ht => (hres.2.1 t ht).1, y, hres.1, hya, hres.2.1,
    fun pc hpc t ht => (hres.2.2.1 pc hpc t ht).1⟩

end CatalanCore.Uniform.Decay.Machine
