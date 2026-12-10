module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.UpperMatching
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

def finiteRawFrame {P : Parameters} {C : Curve P} {k : Fin 6} (E : EndpointPhases C k)
    (j : ℕ) (t χ : ℂ) (o : Offset P) : ℂ → Mat :=
  rawFrame (finiteCorrectedUpper E j t χ o) (Beta.jump (Beta.tuple P j o) t χ (endpointCentre C k))

theorem EndDisc.upper_matching_disc {P : Parameters} (hP : Admissible P) {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) {δ : ℝ} {D : Lenses} (hD : D.Adapted C δ) :
    ∃ r > (0 : ℝ), r ≤ B.radius ∧ ∀ j : ℕ, ∀ t : ℂ, t ≠ 0 → ∀ χ : ℂ, ∀ o : Offset P,
      ∀ z ∈ ball (endpointCentre C k : ℂ) r, 0 < z.im →
        normalizedFrame P C D (finiteRawFrame E) j t χ o z =
          airyApproximation P D k E.f j (gapPhase C j) t o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ z := by
  have he : ∀ᶠ z : ℂ in 𝓝 (endpointCentre C k : ℂ), k = 1 → intervalSq 2 z = Beta.sqUpper z := by
    by_cases hk : k = 1
    · subst k
      change ∀ᶠ z : ℂ in 𝓝 (C.cb : ℂ), (1 : Fin 6) = 1 → intervalSq 2 z = Beta.sqUpper z
      exact (cb_root_germ C).mono (fun _ hz _ => hz)
    · exact Eventually.of_forall (fun _ h => False.elim (hk h))
  obtain ⟨s,hs,hsroot⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨q,hq,hqlens⟩ := endpoint_lens_neighborhood hD k
  let r := min B.radius (min s q)
  refine ⟨r,lt_min B.radius_pos (lt_min hs hq),min_le_left _ _,?_⟩
  intro j t ht χ o z hz him
  have hzB := ball_subset_ball (min_le_left B.radius (min s q)) hz
  have hzs := ball_subset_ball ((min_le_right B.radius (min s q)).trans (min_le_left s q)) hz
  have hzq := ball_subset_ball ((min_le_right B.radius (min s q)).trans (min_le_right s q)) hz
  have hh := B.upper_matching hP hD j ht χ o hzB him (hqlens z hzq).1 (hqlens z hzq).2
    (fun hk => (hsroot hzs hk).trans (Beta.sqUpper_eq_sq him.le))
  simpa only [normalizedFrame,finiteRawFrame,rawFrame,him.le,ite_true,airyApproximation] using hh

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
