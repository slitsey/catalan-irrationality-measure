module

public import CatalanCore.Uniform.Content.Generic.UR.BetaAtomIdx

/-! # Beta template: the pole expression and the window (BT-pole, BT-win)

Design §2.4.  `betaPoleExpr S` is the structural min/max tree of `betaPoleDensity` (RowBetaPole) in
the physical coordinate: one `choose` on `2x ≤ Hdeg`, then `min/max/add/scale` of affine pieces.
It is never bit-expanded.  `Hom e f` says that `e` has discrete value `n · f (p/n)`; the
combinators prove the pole expression has `Hom` the real mirror `poleReal` of `betaPoleDensity`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric

noncomputable section

/-- `e` has discrete value `n · f (p / n)`. -/
def BetaHom (e : GExpr) (f : ℝ → ℝ) : Prop :=
  ∀ (env : List ℤ) (n p : ℕ), 0 < n → e.discAt env n p = (n : ℝ) * f ((p : ℝ) / n)

theorem BetaHom.aff (a b : ℚ) : BetaHom (betaAff a b 0) (fun x => (a : ℝ) + (b : ℝ) * x) := by
  intro env n p hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [betaAff_disc]
  field_simp
  ring

theorem BetaHom.add {e e' : GExpr} {f g : ℝ → ℝ} (h : BetaHom e f) (h' : BetaHom e' g) :
    BetaHom (.add e e') (fun x => f x + g x) := by
  intro env n p hn
  simp only [GExpr.discAt, h env n p hn, h' env n p hn]
  ring

theorem BetaHom.scale {e : GExpr} {f : ℝ → ℝ} (c : ℚ) (h : BetaHom e f) :
    BetaHom (.scale c e) (fun x => (c : ℝ) * f x) := by
  intro env n p hn
  simp only [GExpr.discAt, h env n p hn]
  ring

theorem BetaHom.min {e e' : GExpr} {f g : ℝ → ℝ} (h : BetaHom e f) (h' : BetaHom e' g) :
    BetaHom (.min e e') (fun x => min (f x) (g x)) := by
  intro env n p hn
  simp only [GExpr.discAt, h env n p hn, h' env n p hn]
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]

theorem BetaHom.max {e e' : GExpr} {f g : ℝ → ℝ} (h : BetaHom e f) (h' : BetaHom e' g) :
    BetaHom (.max e e') (fun x => max (f x) (g x)) := by
  intro env n p hn
  simp only [GExpr.discAt, h env n p hn, h' env n p hn]
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg n)]

theorem BetaHom.zero : BetaHom betaZeroE (fun _ => 0) := by
  intro env n p hn
  simp [betaZeroE, GExpr.discAt, Coeff.eval, ICoeff.eval]

/-- A constant-plus-linear piece `a + b x`. -/
abbrev betaLin (a b : ℚ) : GExpr := betaAff a b 0

theorem BetaHom.congr {e : GExpr} {f g : ℝ → ℝ} (h : BetaHom e f) (hfg : ∀ x, f x = g x) :
    BetaHom e g := by
  intro env n p hn
  rw [h env n p hn, ← hfg]

/-! ### The real mirror -/

def lowR (S : BetaScheme) (x : ℝ) : ℝ := max 0 (min (S.A : ℝ) ((S.L : ℝ) - x) - (S.b : ℝ))
def highR (S : BetaScheme) (x : ℝ) : ℝ :=
  max 0 (min x (S.L : ℝ) - max (S.b : ℝ) ((S.Hdeg : ℝ) - x))
def remR (S : BetaScheme) (x : ℝ) : ℝ := (S.L : ℝ) - (S.b : ℝ) - lowR S x - highR S x
def excR (S : BetaScheme) (x : ℝ) : ℝ :=
  max 0 (min (S.b : ℝ) ((S.Hdeg : ℝ) - x) - max 0 ((S.L : ℝ) - x))

/-- The real mirror of `betaPoleDensity` (below `Hdeg`). -/
def poleReal (S : BetaScheme) (x : ℝ) : ℝ :=
  if 2 * x ≤ (S.Hdeg : ℝ) then
    2 * (S.n : ℝ) - max 0 (min (min x ((S.L : ℝ) - x)) (S.A : ℝ) -
      max (S.b : ℝ) ((S.Hdeg : ℝ) - 2 * x) - (S.q : ℝ))
  else
    min (2 * (S.n : ℝ)) (min ((S.n : ℝ) + remR S x) (2 * remR S x + lowR S x + excR S x))

theorem betaPoleDensity_cast (S : BetaScheme) (x : ℚ) (hx : ¬ (x > S.Hdeg)) :
    ((betaPoleDensity S x : ℚ) : ℝ) = poleReal S (x : ℝ) := by
  unfold betaPoleDensity poleReal
  rw [if_neg hx]
  by_cases h : 2 * x ≤ S.Hdeg
  · rw [if_pos h, if_pos (by exact_mod_cast h)]
    push_cast
    rfl
  · rw [if_neg h, if_neg (by exact_mod_cast h)]
    simp only [remR, lowR, highR, excR]
    push_cast
    rfl

/-! ### The expression -/

def poleLowE (S : BetaScheme) : GExpr :=
  .max betaZeroE (.add (.min (betaLin S.A 0) (betaLin S.L (-1))) (betaLin (-S.b) 0))

def poleHighE (S : BetaScheme) : GExpr :=
  .max betaZeroE (.add (.min (betaLin 0 1) (betaLin S.L 0))
    (.scale (-1) (.max (betaLin S.b 0) (betaLin S.Hdeg (-1)))))

def poleRemE (S : BetaScheme) : GExpr :=
  .add (betaLin (S.L - S.b) 0) (.scale (-1) (.add (poleLowE S) (poleHighE S)))

def poleExcE (S : BetaScheme) : GExpr :=
  .max betaZeroE (.add (.min (betaLin S.b 0) (betaLin S.Hdeg (-1)))
    (.scale (-1) (.max betaZeroE (betaLin S.L (-1)))))

/-- First branch (`2x ≤ Hdeg`). -/
def poleLowerE (S : BetaScheme) : GExpr :=
  .add (betaLin (2 * S.n) 0)
    (.scale (-1) (.max betaZeroE (.add (.min (.min (betaLin 0 1) (betaLin S.L (-1))) (betaLin S.A 0))
      (.add (.scale (-1) (.max (betaLin S.b 0) (betaLin S.Hdeg (-2)))) (betaLin (-S.q) 0)))))

/-- Second branch (`2x > Hdeg`). -/
def poleUpperE (S : BetaScheme) : GExpr :=
  .min (betaLin (2 * S.n) 0)
    (.min (.add (betaLin S.n 0) (poleRemE S))
      (.add (.scale 2 (poleRemE S)) (.add (poleLowE S) (poleExcE S))))

/-- The pole density in the physical coordinate, as a structural min/max tree. -/
def betaPoleExpr (S : BetaScheme) : GExpr :=
  .choose (.affine ⟨.physical, betaC S.Hdeg, betaC (-2), betaC 0⟩ false)
    (poleLowerE S) (poleUpperE S)

theorem poleLowE_hom (S : BetaScheme) : BetaHom (poleLowE S) (lowR S) := by
  have := BetaHom.max BetaHom.zero
    (((BetaHom.aff S.A 0).min (BetaHom.aff S.L (-1))).add (BetaHom.aff (-S.b) 0))
  refine this.congr fun x => ?_
  simp only [lowR]
  push_cast
  ring_nf

theorem poleHighE_hom (S : BetaScheme) : BetaHom (poleHighE S) (highR S) := by
  have := BetaHom.max BetaHom.zero
    (((BetaHom.aff 0 1).min (BetaHom.aff S.L 0)).add
      (((BetaHom.aff S.b 0).max (BetaHom.aff S.Hdeg (-1))).scale (-1)))
  refine this.congr fun x => ?_
  simp only [highR]
  push_cast
  ring_nf

theorem poleRemE_hom (S : BetaScheme) : BetaHom (poleRemE S) (remR S) := by
  have := (BetaHom.aff (S.L - S.b) 0).add (((poleLowE_hom S).add (poleHighE_hom S)).scale (-1))
  refine this.congr fun x => ?_
  simp only [remR]
  push_cast
  ring

theorem poleExcE_hom (S : BetaScheme) : BetaHom (poleExcE S) (excR S) := by
  have := BetaHom.max BetaHom.zero
    (((BetaHom.aff S.b 0).min (BetaHom.aff S.Hdeg (-1))).add
      ((BetaHom.zero.max (BetaHom.aff S.L (-1))).scale (-1)))
  refine this.congr fun x => ?_
  simp only [excR]
  push_cast
  ring_nf

theorem poleLowerE_hom (S : BetaScheme) : BetaHom (poleLowerE S)
    (fun x => 2 * (S.n : ℝ) - max 0 (min (min x ((S.L : ℝ) - x)) (S.A : ℝ) -
      max (S.b : ℝ) ((S.Hdeg : ℝ) - 2 * x) - (S.q : ℝ))) := by
  have := (BetaHom.aff (2 * S.n) 0).add
    ((BetaHom.max BetaHom.zero
      ((((BetaHom.aff 0 1).min (BetaHom.aff S.L (-1))).min (BetaHom.aff S.A 0)).add
        (((BetaHom.aff S.b 0).max (BetaHom.aff S.Hdeg (-2))).scale (-1) |>.add
          (BetaHom.aff (-S.q) 0)))).scale (-1))
  refine this.congr fun x => ?_
  push_cast
  ring_nf

theorem poleUpperE_hom (S : BetaScheme) : BetaHom (poleUpperE S)
    (fun x => min (2 * (S.n : ℝ)) (min ((S.n : ℝ) + remR S x)
      (2 * remR S x + lowR S x + excR S x))) := by
  have := (BetaHom.aff (2 * S.n) 0).min
    (((BetaHom.aff S.n 0).add (poleRemE_hom S)).min
      (((poleRemE_hom S).scale 2).add ((poleLowE_hom S).add (poleExcE_hom S))))
  refine this.congr fun x => ?_
  push_cast
  ring_nf

theorem betaPoleExpr_hom (S : BetaScheme) : BetaHom (betaPoleExpr S) (poleReal S) := by
  intro env n p hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold betaPoleExpr
  simp only [GExpr.discAt]
  by_cases h : 2 * ((p : ℝ) / n) ≤ (S.Hdeg : ℝ)
  · have hg : (Guard.affine ⟨.physical, betaC S.Hdeg, betaC (-2), betaC 0⟩ false).disc env n p := by
      simp only [Guard.disc, Affine.disc, betaC, Coeff.eval, ICoeff.eval]
      simp only [Bool.false_eq_true, if_false]
      push_cast
      have z : (0 : ℝ) * 1 / (n : ℝ) = 0 := by simp
      linarith
    rw [if_pos hg, poleLowerE_hom S env n p hn]
    unfold poleReal
    rw [if_pos h]
  · have hg : ¬ (Guard.affine ⟨.physical, betaC S.Hdeg, betaC (-2), betaC 0⟩ false).disc env n p := by
      simp only [Guard.disc, Affine.disc, betaC, Coeff.eval, ICoeff.eval]
      simp only [Bool.false_eq_true, if_false]
      push_cast
      have z : (0 : ℝ) * 1 / (n : ℝ) = 0 := by simp
      linarith
    rw [if_neg hg, poleUpperE_hom S env n p hn]
    unfold poleReal
    rw [if_neg h]

end

end CatalanCore.Uniform.Content.Generic.UR
