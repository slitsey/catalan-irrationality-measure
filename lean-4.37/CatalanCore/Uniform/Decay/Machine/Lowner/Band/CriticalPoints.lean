module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Certificate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Catalogue

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem P_polynomial_ne_zero (d : Data) (h : d.Admissible) : d.P ≠ 0 := by
  intro hz
  apply d.piValue_ne_zero h.η_pos I_mem_upper
  simp [Data.piValue,hz,CoverAux.eval]

theorem N_polynomial_ne_zero (d : Data) (h : d.Admissible) : d.N ≠ 0 := by
  intro hz
  apply d.piValue_ne_zero h.η_pos I_mem_upper
  rw [← h.tip_mark,hz]
  simp [CoverAux.eval]

theorem zero_discriminant_named (d : Data) (h : d.Admissible) {x : ℝ}
    (hz : d.N.eval x^2-d.E.eval x = 0) : d.H.eval x = 0 ∨ x ∈ d.roots := by
  by_cases hH : d.H.eval x = 0
  · exact Or.inl hH
  have hc := congrArg (fun p : Polynomial ℝ => CoverAux.eval p (x : ℂ)) h.characteristic
  simp only [CoverAux.eval_sub,CoverAux.eval_pow,CoverAux.eval_mul,CoverAux.eval_C] at hc
  have hleft : CoverAux.eval d.N (x : ℂ)^2-CoverAux.eval d.E (x : ℂ) = 0 := by
    rw [eval_real,eval_real]
    exact_mod_cast hz
  rw [hleft] at hc
  have hHc : CoverAux.eval d.H (x : ℂ) ≠ 0 := by rw [eval_real]; exact_mod_cast hH
  have hQc : CoverAux.eval d.Q (x : ℂ) ≠ 0 := by
    rw [eval_real]
    exact_mod_cast ne_of_gt (Q_eval_positive d h x)
  have hAc : (d.A : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt h.A_pos
  have hp := mul_ne_zero (mul_ne_zero hAc (pow_ne_zero 2 hHc)) hQc
  have hb := (mul_eq_zero.mp hc.symm).resolve_left hp
  rw [CoverAux.eval_branches] at hb
  obtain ⟨r,hr,he⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hb)
  have hxr : x = r := by exact_mod_cast (sub_eq_zero.mp he)
  exact Or.inr (hxr ▸ hr)

noncomputable def realTracePoints (d : Data) : Finset ℝ := by
  classical
  exact d.P.roots.toFinset ∪ {1,d.e} ∪ d.H.roots.toFinset ∪
    (d.N.roots.toFinset.filter fun x => d.E.eval x < 0) ∪ d.roots.toFinset

theorem realTracePoints_regular (d : Data) (h : d.Admissible) {x : ℝ}
    (hx : x ∉ realTracePoints d) :
    CoverAux.eval d.P (x : ℂ) ≠ 0 ∧ x ≠ 1 ∧ x ≠ d.e ∧
      d.H.eval x ≠ 0 ∧ (∀ r ∈ d.roots, x ≠ r) ∧ (d.E.eval x < 0 → d.N.eval x ≠ 0) := by
  classical
  have hP : d.P.eval x ≠ 0 := by
    intro hz
    have hr := (Polynomial.mem_roots (P_polynomial_ne_zero d h)).mpr hz
    exact hx (by simp [realTracePoints,hr])
  have hH : d.H.eval x ≠ 0 := by
    intro hz
    have hr := (Polynomial.mem_roots (H_polynomial_ne_zero d h)).mpr hz
    exact hx (by simp [realTracePoints,hr])
  refine ⟨?_,?_,?_,hH,?_,?_⟩
  · rw [eval_real]
    exact_mod_cast hP
  · intro he
    exact hx (by simp [realTracePoints,he])
  · intro he
    exact hx (by simp [realTracePoints,he])
  · intro r hr he
    exact hx (by simp [realTracePoints,he,hr])
  · intro hE hz
    have hr := (Polynomial.mem_roots (N_polynomial_ne_zero d h)).mpr hz
    exact hx (by simp [realTracePoints,hr,hE])

theorem regular_E_ne_zero (d : Data) {x : ℝ}
    (hp : CoverAux.eval d.P (x : ℂ) ≠ 0) (h1 : x ≠ 1) (he : x ≠ d.e) : d.E.eval x ≠ 0 := by
  have hh := pow_ne_zero 2 (d.piExtension_ne_zero x hp h1 he)
  rw [piExtension_square,eval_real] at hh
  exact_mod_cast hh

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
