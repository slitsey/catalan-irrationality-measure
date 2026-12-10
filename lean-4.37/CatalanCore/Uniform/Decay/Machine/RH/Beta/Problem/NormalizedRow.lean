module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.FullDensity

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set MeasureTheory Bornology Matrix

noncomputable def fullMomentTarget (p : Tuple) (t k u v w d : ℂ) (c : Fin p.n) : ℂ :=
  -(u * moment p t k ((p.n : ℤ) - p.g) c + v * moment p t k (-1 - p.g) c +
    w * constantMoment p c) + if (c : ℕ) = p.n - 1 then -(2 * Real.pi * Complex.I) * d else 0

noncomputable def solveFullMoments (p : Tuple) (t k u v w d : ℂ) : Fin p.n → ℂ :=
  solveMoments p t k (fullMomentTarget p t k u v w d)

theorem fullDensity_solved_moment {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    (u v w d : ℂ) (c : Fin p.n) :
    (∫ s in Icc (0 : ℝ) 1, fullDensity p t k u v w (solveFullMoments p t k u v w d) s * (s : ℂ) ^ (c : ℕ)) =
      if (c : ℕ) = p.n - 1 then -(2 * Real.pi * Complex.I) * d else 0 := by
  rw [fullDensity_moment hp t k u v w]
  have hh := congrFun (solveMoments_pairing hD (fullMomentTarget p t k u v w d)) c
  change (∑ r : Fin p.n, solveFullMoments p t k u v w d r * entry p t k r c) =
    fullMomentTarget p t k u v w d c at hh
  rw [hh]
  unfold fullMomentTarget
  ring

theorem isRow_fullRow_normalized {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    (u v w d : ℂ) :
    IsRow p t k ![u * 2 ^ p.n, v * 2, w, d]
      (fullRow p t k u v w (solveFullMoments p t k u v w d)) := by
  let x := solveFullMoments p t k u v w d
  have hlocal := fullRow_local hp t k u v w x
  refine ⟨hlocal.holo, hlocal.jump, hlocal.zero, hlocal.one, hlocal.neg_one, ?_⟩
  have hlast : Tendsto (fun z => fullRow p t k u v w x z 3 * z ^ p.n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 d) := by
    apply fullRow_last_limit hp t k u v w d x
    · intro c hc
      have hc' : c < p.n := by omega
      have hh := fullDensity_solved_moment hp hD u v w d ⟨c, hc'⟩
      simpa only [Fin.val_mk, if_neg (show c ≠ p.n - 1 by omega)] using hh
    · have hc : p.n - 1 < p.n := by have hn := hp.1; omega
      have hh := fullDensity_solved_moment hp hD u v w d ⟨p.n - 1, hc⟩
      simpa [x] using hh
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact fullRow_first_limit hp t k u v w x
  · exact fullRow_second_limit hp t k u v w x
  · exact fullRow_third_limit hp t k u v w x
  · exact hlast

theorem exists_normalized_row {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    (a : Fin 4 → ℂ) : ∃ v, IsRow p t k a v := by
  let u : ℂ := a 0 / 2 ^ p.n
  let v : ℂ := a 1 / 2
  let w : ℂ := a 2
  let d : ℂ := a 3
  have ha : ![u * 2 ^ p.n, v * 2, w, d] = a := by
    funext i
    fin_cases i
    · change (a 0 / (2 : ℂ) ^ p.n) * 2 ^ p.n = a 0
      exact div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))
    · change (a 1 / (2 : ℂ)) * 2 = a 1
      exact div_mul_cancel₀ _ (by norm_num)
    · rfl
    · rfl
  exact ⟨_, ha ▸ isRow_fullRow_normalized hp hD u v w d⟩

theorem exists_matrix_solution {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0) :
    ∃ Y, IsSol p t k Y := by
  classical
  choose v hv using (fun r : Fin 4 => exists_normalized_row hp hD (Pi.single r 1))
  exact ⟨fun z r => v r z, fun r => hv r⟩

#print axioms exists_matrix_solution

end CatalanCore.Uniform.Decay.Machine.RH.Beta
