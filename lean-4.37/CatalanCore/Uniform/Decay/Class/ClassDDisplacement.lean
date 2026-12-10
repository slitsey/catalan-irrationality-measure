module

public import CatalanCore.Uniform.Decay.Class.ClassDData

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class

open Finset Matrix Polynomial
open CatalanCore.Rect CatalanCore.Uniform.Support

private theorem seqFullN_map_complex (f g : ℕ → ℚ)
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (c : ι → ℕ) (xs ys : κ → ℕ) (z : ℂ) :
    (seqFullN f g c xs ys (X : ℚ[X])).map (Polynomial.aeval z : ℚ[X] →ₐ[ℚ] ℂ) =
      seqFullN f g c xs ys z := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [seqFullN, Blk, Matrix.fromBlocks, Matrix.one_apply]
  by_cases h : a = b <;> simp [h]

/-- The coefficient of each displacement power is the paired central minor.
Every newly selected common node contributes exactly one factor of h. -/
theorem eval_add_eq_sum_probes (D : ClassDDesign) (i : D.geometry.Index) (h : ℂ) :
    Polynomial.aeval ((D.centre : ℂ) + h) (D.familyOf.Q i) =
      ∑ T ∈ (Finset.univ : Finset i.2).powerset,
        h ^ (i.2.card - T.card) * D.centralMinor i T := by
  classical
  let f := D.value i.1
  let g := D.diagonal i.1
  let c : i.2 → ℕ := fun a => ((a.1 : (D.geometry i.1).C) : ℕ)
  let xs := (D.geometry i.1).xs
  let ys := (D.geometry i.1).ys
  let z : ℂ := D.centre
  change Polynomial.aeval (z + h) (seqFullN f g c xs ys (X : ℚ[X])).det = _
  have heval := (Polynomial.aeval (z + h)).toRingHom.map_det
    (seqFullN f g c xs ys (X : ℚ[X]))
  change Polynomial.aeval (z + h) (seqFullN f g c xs ys (X : ℚ[X])).det =
    ((seqFullN f g c xs ys (X : ℚ[X])).map (Polynomial.aeval (z + h))).det at heval
  rw [seqFullN_map_complex] at heval
  rw [heval]
  let A : Matrix i.2 i.2 ℂ := Matrix.of fun a b => algebraMap ℚ ℂ (lw f g (c a) (c b))
  let B := Matrix.of fun a j => (algebraMap ℚ ℂ (lw f g (c a) (ys j)) : ℂ)
  let C := Matrix.of fun j a => (algebraMap ℚ ℂ (lw f g (xs j) (c a)) : ℂ)
  let E := Matrix.of fun j k => (algebraMap ℚ ℂ (lw f g (xs j) (ys k)) : ℂ)
  change (Blk A B C E (z+h)).det = _
  rw [det_blk_expansion A B C E z h]
  apply Finset.sum_congr rfl
  intro T _
  have hm : (blkRestrict A B C E T z).det = D.centralMinor i T := rfl
  rw [hm, Fintype.card_coe]

end CatalanCore.Uniform.Decay.Class
