module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
attribute [local instance] Classical.propDecidable

/-- The two boundary values of the common exponential diagonal. -/
noncomputable def outerSide {P : Parameters} (C : Curve P) (j : ℕ) (upper : Bool) (x : ℝ) : Mat :=
  Matrix.diagonal fun a => Complex.exp ((P.n0 * j : ℝ) *
    (if upper then C.g a x else star (C.g a x))) *
    (![1, freePhase C j, 1, 1] : Fin 4 → ℂ) a

/-- Boundary lens values on one open real interval. First-lens membership at the real
point is frozen; a first-lens frontier through that point is handled as its own small seam.
The band openings have opposite signs on their two sides. -/
noncomputable def lensSide (P : Parameters) (D : Lenses) (j : ℕ) (t k : ℂ)
    (o : Offset P) (I : Fin 9) (upper : Bool) (x : ℝ) : Mat :=
  let p := Beta.tuple P j o
  let q := if upper then Beta.z₂ x else star (Beta.z₂ x)
  let c := q ^ (2 * p.g) * (if (x : ℂ) ∈ D.left then 1 else if (x : ℂ) ∈ D.right then k else 0)
  let s : ℂ := if upper then -1 else 1
  let r := if I = 1 then s * (rawRowWeight p t false x)⁻¹
    else if I = 7 then s * (rawRowWeight p t true x)⁻¹ else 0
  let b := if I = 4 then s * ((x : ℂ) ^ p.b * (1 - (x : ℂ)) ^ p.q)⁻¹ else 0
  (1 + Matrix.single 1 0 c) * (1 + Matrix.single 2 0 r) * (1 + Matrix.single 3 2 b)

/-- The physical real jump after the exponential diagonal and the ordered raw lenses. -/
noncomputable def jump {P : Parameters} (C : Curve P) (D : Lenses) (j : ℕ) (t k : ℂ)
    (o : Offset P) (I : Fin 9) (x : ℝ) : Mat :=
  outerSide C j false x * (lensSide P D j t k o I false x)⁻¹ *
    Beta.jump (Beta.tuple P j o) t k x x * lensSide P D j t k o I true x *
    (outerSide C j true x)⁻¹

/-- The physical model jump: column a is the weighted sheet selected on interval I. -/
noncomputable def model (P : Parameters) (C : Curve P) (j : ℕ) (t : ℂ)
    (o : Offset P) (I : Fin 9) (x : ℝ) : Mat :=
  fun r a => if r = Ends.sheet I a then
    weights P o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t I a x else 0


end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
