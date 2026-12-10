module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntRun
public import CatalanCore.Uniform.Content.Generic.UR.GuardedTerms
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityCompile

/-! # Integer evaluator, IE3a: clipping an integer window by integer atoms

The plain `clipped lo hi gs v` goes through `guardedClip`, which starts from `RootFraction.ofRat lo`
and restricts by `RootAtom.toScaledInt`.  The integer evaluator starts from the unnormalised integer
endpoints and restricts by atoms built from integer data; these are positive integer multiples of the
plain scaled atoms.  `restrict_congr` shows the restriction is invariant, in value, under both changes,
so `clippedI_toRun` equals the plain `clipped`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
open CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile (Run)

/-- A point as a `RootFraction`. -/
def fracOfPt (p : Pt) : RootFraction := ⟨p.num, (p.den : ℤ)⟩

/-- A `RootFraction` as a point (denominator read through `toNat`). -/
def ptOfFrac (x : RootFraction) : Pt := ⟨x.num, x.den.toNat⟩

theorem fracOfPt_den (p : Pt) (h : p.Ok) : 0 < (fracOfPt p).den := by
  unfold fracOfPt Pt.Ok at *; simp only; exact_mod_cast h

theorem fracOfPt_toRat (p : Pt) : (fracOfPt p).toRat = p.toRat := by
  simp [fracOfPt, RootFraction.toRat, Pt.toRat, Rat.divInt_eq_div]

theorem ptOfFrac_ok (x : RootFraction) (h : 0 < x.den) : (ptOfFrac x).Ok := by
  unfold ptOfFrac Pt.Ok; simp only; omega

theorem ptOfFrac_toRat (x : RootFraction) (h : 0 < x.den) : (ptOfFrac x).toRat = x.toRat := by
  have h1 : ((x.den.toNat : ℕ) : ℤ) = x.den := Int.toNat_of_nonneg h.le
  have h2 : ((x.den.toNat : ℕ) : ℚ) = (x.den : ℚ) := by exact_mod_cast h1
  unfold ptOfFrac Pt.toRat RootFraction.toRat
  rw [Rat.divInt_eq_div]
  simp only
  rw [h2]

/-- The integer atom `g'` is a positive integer multiple of the scaled plain atom `g`. -/
def AtomRep (g' g : RootIntAtom) : Prop :=
  ∃ m : ℤ, 0 < m ∧ g'.slope = m * g.slope ∧ g'.intercept = m * g.intercept ∧ g'.strict = g.strict

private theorem toRat_mul (m a b : ℤ) (hm : 0 < m) (hb : 0 < b) :
    (RootFraction.toRat ⟨m * a, m * b⟩) = RootFraction.toRat ⟨a, b⟩ := by
  simp only [RootFraction.toRat, Rat.divInt_eq_div]
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  exact mul_div_mul_left _ _ hm'

private theorem lt_congr (a b a' b' : RootFraction) (ha : 0 < a.den) (hb : 0 < b.den)
    (ha' : 0 < a'.den) (hb' : 0 < b'.den) (ea : a.toRat = a'.toRat) (eb : b.toRat = b'.toRat) :
    a.lt b = a'.lt b' := by
  have h1 := RootFraction.toRat_lt a b ha hb
  have h2 := RootFraction.toRat_lt a' b' ha' hb'
  rw [ea, eb] at h1
  exact Bool.eq_iff_iff.mpr (h1.trans h2.symm)

/-- Equal value and positive denominators. -/
def FracRel (x y : RootFraction) : Prop := 0 < x.den ∧ 0 < y.den ∧ x.toRat = y.toRat

/-- The restriction is invariant, in value, under equal-valued endpoints and a positive multiple of the
atom. -/
theorem restrict_congr (i i' : RootIntInterval) (g g' : RootIntAtom) (hg : AtomRep g' g)
    (hl : FracRel i.lower i'.lower) (hr : FracRel i.upper i'.upper) :
    FracRel (i.restrict g).lower (i'.restrict g').lower ∧
      FracRel (i.restrict g).upper (i'.restrict g').upper := by
  obtain ⟨m, hm, hs, hc, hst⟩ := hg
  obtain ⟨hl1, hl2, hl3⟩ := hl
  obtain ⟨hr1, hr2, hr3⟩ := hr
  unfold RootIntInterval.restrict
  by_cases hp : 0 < g.slope
  · have hp' : 0 < g'.slope := by rw [hs]; exact Int.mul_pos hm hp
    rw [if_pos hp, if_pos hp']
    have hroot : (RootFraction.toRat ⟨-g'.intercept, g'.slope⟩) = RootFraction.toRat ⟨-g.intercept, g.slope⟩ := by
      have := toRat_mul m (-g.intercept) g.slope hm hp
      rw [hs, hc]
      simpa [mul_neg] using this
    have hcmp := lt_congr i.lower ⟨-g.intercept, g.slope⟩ i'.lower ⟨-g'.intercept, g'.slope⟩ hl1 hp hl2 hp'
      hl3 hroot.symm
    by_cases h : i.lower.lt ⟨-g.intercept, g.slope⟩ = true
    · have h' : i'.lower.lt ⟨-g'.intercept, g'.slope⟩ = true := by rw [← hcmp]; exact h
      rw [if_pos h, if_pos h']
      exact ⟨⟨hp, hp', hroot.symm⟩, ⟨hr1, hr2, hr3⟩⟩
    · have h' : ¬ i'.lower.lt ⟨-g'.intercept, g'.slope⟩ = true := by rw [← hcmp]; exact h
      rw [if_neg h, if_neg h']
      exact ⟨⟨hl1, hl2, hl3⟩, ⟨hr1, hr2, hr3⟩⟩
  · by_cases hn : g.slope < 0
    · have hn' : g'.slope < 0 := by rw [hs]; exact Int.mul_neg_of_pos_of_neg hm hn
      have hp'' : ¬ 0 < g'.slope := by omega
      rw [if_neg hp, if_neg hp'', if_pos hn, if_pos hn']
      have hpos : 0 < -g.slope := by omega
      have hpos' : 0 < -g'.slope := by omega
      have hroot : (RootFraction.toRat ⟨g'.intercept, -g'.slope⟩) = RootFraction.toRat ⟨g.intercept, -g.slope⟩ := by
        have := toRat_mul m g.intercept (-g.slope) hm hpos
        rw [hs, hc]
        simpa [mul_neg] using this
      have hcmp := lt_congr ⟨g.intercept, -g.slope⟩ i.upper ⟨g'.intercept, -g'.slope⟩ i'.upper hpos hr1 hpos' hr2
        hroot.symm hr3
      by_cases h : (⟨g.intercept, -g.slope⟩ : RootFraction).lt i.upper = true
      · have h' : (⟨g'.intercept, -g'.slope⟩ : RootFraction).lt i'.upper = true := by rw [← hcmp]; exact h
        rw [if_pos h, if_pos h']
        exact ⟨⟨hl1, hl2, hl3⟩, ⟨hpos, hpos', hroot.symm⟩⟩
      · have h' : ¬ (⟨g'.intercept, -g'.slope⟩ : RootFraction).lt i'.upper = true := by rw [← hcmp]; exact h
        rw [if_neg h, if_neg h']
        exact ⟨⟨hl1, hl2, hl3⟩, ⟨hr1, hr2, hr3⟩⟩
    · have h0 : g.slope = 0 := by omega
      have h0' : g'.slope = 0 := by rw [hs, h0]; simp
      have hp' : ¬ 0 < g'.slope := by omega
      have hn' : ¬ g'.slope < 0 := by omega
      rw [if_neg hp, if_neg hn, if_neg hp', if_neg hn']
      have hcond : (decide (g'.intercept < 0) || (g'.strict && decide (g'.intercept = 0))) =
          (decide (g.intercept < 0) || (g.strict && decide (g.intercept = 0))) := by
        rw [hc, hst]
        have e1 : decide (m * g.intercept < 0) = decide (g.intercept < 0) := by
          apply decide_eq_decide.mpr
          constructor
          · intro h; by_contra h2; push_neg at h2; have := Int.mul_nonneg hm.le h2; omega
          · intro h; exact Int.mul_neg_of_pos_of_neg hm h
        have e2 : decide (m * g.intercept = 0) = decide (g.intercept = 0) := by
          apply decide_eq_decide.mpr
          constructor
          · intro h; rcases Int.mul_eq_zero.mp h with h | h
            · omega
            · exact h
          · intro h; rw [h]; simp
        rw [e1, e2]
      by_cases hb : (decide (g.intercept < 0) || (g.strict && decide (g.intercept = 0))) = true
      · have hb' : (decide (g'.intercept < 0) || (g'.strict && decide (g'.intercept = 0))) = true := by
          rw [hcond]; exact hb
        rw [if_pos hb, if_pos hb']
        exact ⟨⟨hl1, hl2, hl3⟩, ⟨hl1, hl2, hl3⟩⟩
      · have hb' : ¬ (decide (g'.intercept < 0) || (g'.strict && decide (g'.intercept = 0))) = true := by
          rw [hcond]; exact hb
        rw [if_neg hb, if_neg hb']
        exact ⟨⟨hl1, hl2, hl3⟩, ⟨hr1, hr2, hr3⟩⟩

/-- Pairwise atom representation. -/
inductive AtomsRep : List RootIntAtom → List RootIntAtom → Prop
  | nil : AtomsRep [] []
  | cons {g' g : RootIntAtom} {gs' gs : List RootIntAtom} :
      AtomRep g' g → AtomsRep gs' gs → AtomsRep (g' :: gs') (g :: gs)

theorem foldl_restrict_congr (gs' gs : List RootIntAtom) (h : AtomsRep gs' gs) :
    ∀ (i i' : RootIntInterval), FracRel i.lower i'.lower → FracRel i.upper i'.upper →
      FracRel (gs.foldl (fun i g => i.restrict g) i).lower (gs'.foldl (fun i g => i.restrict g) i').lower ∧
      FracRel (gs.foldl (fun i g => i.restrict g) i).upper (gs'.foldl (fun i g => i.restrict g) i').upper := by
  induction h with
  | nil => intro i i' hl hr; exact ⟨hl, hr⟩
  | cons hg _ ih =>
    intro i i' hl hr
    have := restrict_congr i i' _ _ hg hl hr
    exact ih _ _ this.1 this.2

/-- Integer-endpoint clipping, then the run (if live). -/
def clippedI {α : Type} (lo hi : Pt) (gs : List RootIntAtom) (v : α) : List (R α) :=
  let i := gs.foldl (fun i g => i.restrict g) (⟨fracOfPt lo, fracOfPt hi⟩ : RootIntInterval)
  if i.live then [⟨ptOfFrac i.lower, ptOfFrac i.upper, v⟩] else []

theorem clippedI_ok {α : Type} (lo hi : Pt) (hl : lo.Ok) (hh : hi.Ok) (gsI : List RootIntAtom) (v : α) :
    ∀ r ∈ clippedI lo hi gsI v, r.Ok := by
  intro r hr
  unfold clippedI at hr
  simp only at hr
  split at hr
  · rename_i hlive
    simp at hr
    subst hr
    have hb : ∀ (gs : List RootIntAtom) (i : RootIntInterval), 0 < i.lower.den → 0 < i.upper.den →
        0 < (gs.foldl (fun i g => i.restrict g) i).lower.den ∧
          0 < (gs.foldl (fun i g => i.restrict g) i).upper.den := by
      intro gs
      induction gs with
      | nil => intro i h1 h2; exact ⟨h1, h2⟩
      | cons g gs ih =>
        intro i h1 h2
        have := RootIntInterval.restrict_bounds i g h1 h2
        exact ih _ this.1 this.2.1
    have := hb gsI ⟨fracOfPt lo, fracOfPt hi⟩ (fracOfPt_den lo hl) (fracOfPt_den hi hh)
    exact ⟨ptOfFrac_ok _ this.1, ptOfFrac_ok _ this.2⟩
  · simp at hr

theorem clippedI_toRun {α : Type} (lo hi : Pt) (hl : lo.Ok) (hh : hi.Ok) (gsI : List RootIntAtom)
    (gs : List RootAtom) (h : AtomsRep gsI (gs.map RootAtom.toScaledInt)) (v : α) :
    (clippedI lo hi gsI v).map R.toRun =
      GExpr.HeadCompile.clipped lo.toRat hi.toRat gs v := by
  have hfold := foldl_restrict_congr gsI (gs.map RootAtom.toScaledInt) h
    (⟨RootFraction.ofRat lo.toRat, RootFraction.ofRat hi.toRat⟩ : RootIntInterval)
    (⟨fracOfPt lo, fracOfPt hi⟩ : RootIntInterval)
    ⟨by simp [RootFraction.ofRat]; exact_mod_cast lo.toRat.den_pos, fracOfPt_den lo hl,
      by rw [fracOfPt_toRat]; exact Rat.num_divInt_den _⟩
    ⟨by simp [RootFraction.ofRat]; exact_mod_cast hi.toRat.den_pos, fracOfPt_den hi hh,
      by rw [fracOfPt_toRat]; exact Rat.num_divInt_den _⟩
  have hmap : gs.foldl (fun i g => i.restrict g.toScaledInt)
      (⟨RootFraction.ofRat lo.toRat, RootFraction.ofRat hi.toRat⟩ : RootIntInterval) =
      (gs.map RootAtom.toScaledInt).foldl (fun i g => i.restrict g)
      (⟨RootFraction.ofRat lo.toRat, RootFraction.ofRat hi.toRat⟩ : RootIntInterval) :=
    (List.foldl_map ..).symm
  unfold clippedI GExpr.HeadCompile.clipped GuardedAffineTerm.emit guardedClip
  simp only
  rw [hmap]
  obtain ⟨⟨hl1, hl2, hl3⟩, ⟨hr1, hr2, hr3⟩⟩ := hfold
  have hcmp := lt_congr _ _ _ _ hl1 hr1 hl2 hr2 hl3 hr3
  unfold RootIntInterval.live
  rw [hcmp]
  by_cases hlive : (gsI.foldl (fun i g => i.restrict g)
      (⟨fracOfPt lo, fracOfPt hi⟩ : RootIntInterval)).lower.lt
      (gsI.foldl (fun i g => i.restrict g) (⟨fracOfPt lo, fracOfPt hi⟩ : RootIntInterval)).upper = true
  · rw [if_pos hlive, if_pos hlive]
    simp only [List.map_cons, List.map_nil, R.toRun]
    simp [ptOfFrac_toRat _ hl2, ptOfFrac_toRat _ hr2, hl3, hr3]
  · rw [if_neg hlive, if_neg hlive]
    rfl

end CatalanCore.Uniform.Content.Generic.UR.IntEval
