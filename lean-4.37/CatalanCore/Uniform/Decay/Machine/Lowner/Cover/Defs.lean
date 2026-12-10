module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Geometry
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Polynomial Set Complex

noncomputable def eval (p : Polynomial ℝ) (z : ℂ) : ℂ :=
  (p.map (algebraMap ℝ ℂ)).eval z

noncomputable def poles (heads : List (ℝ × ℕ)) : Polynomial ℝ :=
  X * (heads.map fun h => (X - C h.1)^h.2).prod

noncomputable def branches (roots : List ℝ) : Polynomial ℝ :=
  (roots.map fun r => X - C r).prod

/-- One cover datum for every finite arm list and real endpoint list. -/
structure Data where
  ξ : ℝ
  η : ℝ
  A : ℝ
  e : ℝ
  heads : List (ℝ × ℕ)
  roots : List ℝ
  N : Polynomial ℝ
  H : Polynomial ℝ

namespace Data

noncomputable def z (d : Data) (w : ℂ) : ℂ := projection d.ξ d.η w
noncomputable def P (d : Data) : Polynomial ℝ := poles d.heads
noncomputable def E (d : Data) : Polynomial ℝ := d.P^2 * (X-C 1) * (X-C d.e)
noncomputable def Q (d : Data) : Polynomial ℝ := (X-C d.ξ)^2 + C (d.η^2)

noncomputable def realRoots (d : Data) (w : ℂ) : ℂ :=
  (d.roots.map fun r : ℝ => Complex.sqrt (d.z w - (r : ℂ))).prod

noncomputable def piValue (d : Data) (w : ℂ) : ℂ :=
  eval d.P (d.z w) * Complex.sqrt (d.z w - 1) * Complex.sqrt (d.z w - d.e)

noncomputable def y (d : Data) (w : ℂ) : ℂ :=
  (Real.sqrt d.A : ℂ) * eval d.H (d.z w) * tipRoot d.η w * d.realRoots w

/-- The zero-free exponential whose logarithm is the marked phase. -/
noncomputable def phaseExp (d : Data) (w : ℂ) : ℂ :=
  (eval d.N (d.z w) + d.y w) / d.piValue w

/-- The finite N1 coefficient and simple-tip conditions, with the marked-zero sheet. -/
structure Admissible (d : Data) : Prop where
  η_pos : 0 < d.η
  A_pos : 0 < d.A
  characteristic : d.N^2 - d.E = C d.A * d.H^2 * d.Q * branches d.roots
  H_tip : eval d.H ((d.ξ : ℂ) + (d.η : ℂ)*I) ≠ 0
  tip_mark : eval d.N ((d.ξ : ℂ) + (d.η : ℂ)*I) = d.piValue I

end Data

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux


