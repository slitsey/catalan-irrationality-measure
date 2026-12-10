module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Density
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.PowerDecay

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology CatalanMeasure.Parametric

def rowExponent (p : Beta.Tuple) : Fin 2 → ℤ := ![-p.g, p.g]
def rowDegree (p : Beta.Tuple) : Fin 2 → ℤ := ![(p.n : ℤ), 1]
def densityOrder (p : Beta.Tuple) (a : Fin 2) : ℤ := p.C - rowExponent p a - rowDegree p a - 1
def densitySlope (P : Parameters) : Fin 2 → ℕ := ![P.b0 + P.q0 + 2 * P.g0, P.n0 + P.b0 + P.q0]

theorem densityOrder_affine (P : Parameters) (j : ℕ) (o : Offset P) (a : Fin 2) :
    densityOrder (Beta.tuple P j o) a = (densitySlope P a : ℤ) * j + densityOrder (offset P o) a := by
  rw [StepsProof.tuple_add_offset]
  fin_cases a <;>
    simp [densityOrder, rowExponent, rowDegree, densitySlope, StepsProof.addTuple,
      Beta.nominal, Parameters.C, Parameters.L, Parameters.n, Parameters.b, Parameters.q,
      Parameters.g, offset]
    <;> ring

theorem densitySlope_pos {P : Parameters} (hP : Admissible P) (a : Fin 2) :
    0 < densitySlope P a := by
  have hn := hP.1
  have hb := hP.2.1
  have hq := hP.2.2.1
  fin_cases a
  · change 0 < P.b0 + P.q0 + 2 * P.g0
    omega
  · change 0 < P.n0 + P.b0 + P.q0
    omega

theorem eventually_density_orders {P : Parameters} (hP : Admissible P) :
    ∀ᶠ j : ℕ in atTop, ∀ o : Offset P, ∀ a : Fin 2,
      1 ≤ densityOrder (Beta.tuple P j o) a ∧ 1 ≤ (Beta.tuple P j o).h ∧ 0 ≤ (Beta.tuple P j o).g := by
  rw [Filter.eventually_all]
  intro o
  rw [Filter.eventually_all]
  intro a
  have hs : (0 : ℤ) < densitySlope P a := by exact_mod_cast densitySlope_pos hP a
  filter_upwards [StepsProof.eventually_affine_ge_one (densitySlope P a) (densityOrder (offset P o) a) hs,
    StepsProof.eventually_tuple_adm hP o] with j hj hp
  rw [← densityOrder_affine P j o a] at hj
  exact ⟨hj, hp.2.2.2.2.2.1, hp.2.1⟩

#print axioms eventually_density_orders

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
