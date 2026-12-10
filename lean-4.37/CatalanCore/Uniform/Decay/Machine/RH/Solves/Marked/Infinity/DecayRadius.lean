module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Orders

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology CatalanMeasure.Parametric

theorem density_power_decay {P : Parameters} (hP : Admissible P) (o : Offset P) (a : Fin 2)
    (S c : ℝ) (hS : 0 < S)
    (hr : (densitySlope P a : ℝ) * Real.log S + (P.h0 : ℝ) * Real.log (1 + S) + c < 0) :
    Tendsto (fun j : ℕ => S ^ (densityOrder (Beta.tuple P j o) a).toNat *
      (1 + S) ^ (Beta.tuple P j o).h.toNat * Real.exp (c * j)) atTop (𝓝 0) := by
  apply affine_power_decay _ _ (densitySlope P a) P.h0 (densityOrder (offset P o) a)
    (offset P o).h c S hS _ _ hr
  · filter_upwards [eventually_density_orders hP] with j hj
    refine ⟨by have hm := (hj o a).1; omega, ?_⟩
    exact_mod_cast densityOrder_affine P j o a
  · filter_upwards [eventually_density_orders hP] with j hj
    refine ⟨by have hh := (hj o a).2.1; omega, ?_⟩
    exact tuple_h_real P j o

theorem exists_density_decay_radius {P : Parameters} (hP : Admissible P)
    (c M : ℝ) (hM : 0 < M) :
    ∃ S : ℝ, 0 < S ∧ S < M ∧ S ≤ 1 ∧ ∀ a : Fin 2,
      (densitySlope P a : ℝ) * Real.log S + (P.h0 : ℝ) * Real.log (1 + S) + c < 0 := by
  let b := min (densitySlope P 0) (densitySlope P 1)
  have hb : 0 < b := lt_min (densitySlope_pos hP 0) (densitySlope_pos hP 1)
  obtain ⟨S, hS, hSM, hS1, hrate⟩ := exists_zero_decay_radius b P.h0 hb c M hM
  refine ⟨S, hS, hSM, hS1, ?_⟩
  intro a
  have hbA : b ≤ densitySlope P a := by
    fin_cases a
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hbR : (b : ℝ) ≤ densitySlope P a := by exact_mod_cast hbA
  have hlog : Real.log S ≤ 0 := Real.log_nonpos hS.le hS1
  have hprod := mul_le_mul_of_nonpos_right hbR hlog
  linarith

#print axioms density_power_decay
#print axioms exists_density_decay_radius

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
