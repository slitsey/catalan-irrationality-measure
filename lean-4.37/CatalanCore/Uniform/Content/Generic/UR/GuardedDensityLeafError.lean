module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityError

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity

theorem GuardedDensity.Affine.disc_sub_cont (a : Affine) (env : List ℤ) (n p : ℕ) :
    a.disc env n p - a.cont env ((p : ℝ) / n) =
      match a.coord with
      | .physical => (a.offset.eval env : ℝ) / n
      | .reciprocal => (a.offset.eval env : ℝ) / p := by
  cases hc : a.coord <;> simp [Affine.disc, Affine.cont, hc, inv_div] <;> ring

theorem GExpr.affine_error (a b offset : Coeff) (env : List ℤ) (n p : ℕ) (hn : 0 < n) :
    (GExpr.affine a b offset).discAt env n p -
        (n : ℝ) * (GExpr.affine a b offset).contAt env ((p : ℝ) / n) =
      (offset.eval env : ℝ) := by
  have hnne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp only [GExpr.discAt, GExpr.contAt]
  field_simp
  <;> ring

theorem GExpr.integer_error (a : IExpr) (env : List ℤ) (n p : ℕ)
    (h : a.disc env n p = a.cont env ((p : ℝ) / n)) :
    (GExpr.integer a).discAt env n p -
        (n : ℝ) * (GExpr.integer a).contAt env ((p : ℝ) / n) = 0 := by
  simp only [GExpr.discAt, GExpr.contAt, h, sub_self]

theorem GExpr.residue_error (a : ReciprocalAffine) (env : List ℤ) (n p : ℕ)
    (hn : 0 < n) (hp : 0 < p)
    (hf : ⌊a.disc env n p⌋ = ⌊a.cont env ((p : ℝ) / n)⌋) :
    (GExpr.residue a).discAt env n p -
        (n : ℝ) * (GExpr.residue a).contAt env ((p : ℝ) / n) =
      (a.offset.eval env : ℝ) := by
  have hnne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hpne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  have hscale : (n : ℝ) * ((p : ℝ) / n) = (p : ℝ) := by field_simp
  have hd : a.disc env n p - a.cont env ((p : ℝ) / n) =
      (a.offset.eval env : ℝ) / p :=
    Affine.disc_sub_cont a.toAffine env n p
  simp only [GExpr.discAt, GExpr.contAt]
  rw [hf, ← mul_assoc, hscale]
  calc
    (p : ℝ) * (a.disc env n p - (⌊a.cont env ((p : ℝ) / n)⌋ : ℤ)) -
        (p : ℝ) * (a.cont env ((p : ℝ) / n) - (⌊a.cont env ((p : ℝ) / n)⌋ : ℤ)) =
      (p : ℝ) * (a.disc env n p - a.cont env ((p : ℝ) / n)) := by ring
    _ = (p : ℝ) * ((a.offset.eval env : ℝ) / p) := by rw [hd]
    _ = (a.offset.eval env : ℝ) := by field_simp

#print axioms GExpr.residue_error

end CatalanCore.Uniform.Content.Generic.UR
