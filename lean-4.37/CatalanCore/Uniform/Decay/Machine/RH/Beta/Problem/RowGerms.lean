module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PolynomialRow

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Matrix Filter Topology

theorem row_germ_of_scalar_germs {p : Tuple} {t k : ℂ} {v : ℂ → Fin 4 → ℂ}
    {P : ℂ → ℂ} (hP : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ P z)
    (hv0 : ∀ z, v z 0 = P (z₂ z)) (hv1 : ∀ z, v z 1 = P (z₁ z))
    {a : ℝ} (hn : a ≠ -1) (h1 : a ≠ 1)
    (hthird : ∃ H : ℂ → ℂ, AnalyticAt ℂ H (a : ℂ) ∧ ∀ᶠ z in 𝓝 (a : ℂ),
      (0 < z.im → v z 2 = H z) ∧ (z.im < 0 → (v z ᵥ* jump p t k a z) 2 = H z))
    (hlast : ∃ K : ℂ → ℂ, AnalyticAt ℂ K (a : ℂ) ∧ ∀ᶠ z in 𝓝 (a : ℂ),
      (0 < z.im → v z 3 = K z) ∧ (z.im < 0 → (v z ᵥ* jump p t k a z) 3 = K z)) :
    ∃ F : ℂ → Fin 4 → ℂ, AnalyticAt ℂ F (a : ℂ) ∧ ∀ᶠ z in 𝓝 (a : ℂ),
      (0 < z.im → v z = F z) ∧ (z.im < 0 → v z ᵥ* jump p t k a z = F z) := by
  obtain ⟨G, hG, hrelG⟩ := firstColumns_jump hP hn h1
  obtain ⟨H, hH, hrelH⟩ := hthird
  obtain ⟨K, hK, hrelK⟩ := hlast
  let F : ℂ → Fin 4 → ℂ := fun z => ![G z 0, G z 1, H z, K z]
  have hF : AnalyticAt ℂ F (a : ℂ) := by
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact (analyticAt_pi_iff.mp hG) 0
    · exact (analyticAt_pi_iff.mp hG) 1
    · exact hH
    · exact hK
  refine ⟨F, hF, ?_⟩
  filter_upwards [hrelG, hrelH, hrelK] with z hzG hzH hzK
  constructor
  · intro hi
    have hg := hzG.1 hi
    funext i
    fin_cases i
    · change v z 0 = G z 0
      rw [hv0]
      exact congrFun hg 0
    · change v z 1 = G z 1
      rw [hv1]
      exact congrFun hg 1
    · exact hzH.1 hi
    · exact hzK.1 hi
  · intro hi
    have hg := hzG.2 hi
    funext i
    fin_cases i
    · change (v z ᵥ* jump p t k a z) 0 = G z 0
      rw [(jump_first_two p t k a z _).1, hv0, hv1]
      exact congrFun hg 0
    · change (v z ᵥ* jump p t k a z) 1 = G z 1
      rw [(jump_first_two p t k a z _).2, hv0, hv1]
      exact congrFun hg 1
    · exact hzH.2 hi
    · exact hzK.2 hi

noncomputable def powerRow (p : Tuple) (t k : ℂ) (r : ℤ) (z : ℂ) : Fin 4 → ℂ :=
  ![z₂ z ^ r, z₁ z ^ r, rowCauchy p t k (r - p.g) z, columnCauchy p t k (r - p.g) z]

theorem powerRow_jump {p : Tuple} (hp : p.Adm) (t k : ℂ) (r : ℤ)
    (hr : -1 ≤ r) (hr' : r ≤ (p.n : ℤ)) (a : ℝ)
    (hn : a ≠ -1) (h0 : a ≠ 0) (h1 : a ≠ 1) :
    ∃ F : ℂ → Fin 4 → ℂ, AnalyticAt ℂ F (a : ℂ) ∧ ∀ᶠ z in 𝓝 (a : ℂ),
      (0 < z.im → powerRow p t k r z = F z) ∧
      (z.im < 0 → powerRow p t k r z ᵥ* jump p t k a z = F z) := by
  have he : -p.g - 1 ≤ r - p.g := by omega
  have he' : r - p.g ≤ (p.n : ℤ) - p.g := by omega
  apply row_germ_of_scalar_germs (P := fun w : ℂ => w ^ r)
    (fun z hz => analyticAt_id.zpow hz) (fun _ => rfl) (fun _ => rfl) hn h1
  · obtain ⟨H, hH, hrel⟩ := rowCauchy_jump_power hp t k r hr hr' hn h0 h1
    refine ⟨H, hH, ?_⟩
    filter_upwards [hrel] with z hz
    refine ⟨hz.1, fun hi => ?_⟩
    have hh := hz.2 hi
    have heq : (powerRow p t k r z ᵥ* jump p t k a z) 2 =
        (powerRowThree p t k r z ᵥ* jump p t k a z) 2 := by
      simp only [jump_third]
      rfl
    exact heq.trans hh
  · by_cases ha : 0 ≤ a ∧ a < 1
    · obtain ⟨K, hK, hrel⟩ := columnCauchy_jump hp t k (r - p.g) he he'
        (show a ∈ Set.Ioo (0 : ℝ) 1 from ⟨lt_of_le_of_ne ha.1 (Ne.symm h0), ha.2⟩)
      refine ⟨K, hK, Eventually.of_forall (fun z => ⟨(hrel z).1, fun hi => ?_⟩)⟩
      rw [jump_fourth, if_pos ha]
      have hb : (p.b.toNat : ℤ) = p.b := Int.toNat_of_nonneg (by have h := hp.2.2.2.1; omega)
      have hq : (p.q.toNat : ℤ) = p.q := Int.toNat_of_nonneg (by have h := hp.2.2.2.2.1; omega)
      have hh := (hrel z).2 hi
      unfold columnExtension at hh
      rw [← zpow_natCast, hb, ← zpow_natCast, hq] at hh
      exact hh
    · have hout : a < 0 ∨ 1 < a := by
        rcases lt_or_ge a 0 with h | h
        · exact Or.inl h
        · exact Or.inr (by by_contra hh; apply ha; exact ⟨h, lt_of_le_of_ne (not_lt.mp hh) h1⟩)
      refine ⟨columnCauchy p t k (r - p.g), analyticAt_columnCauchy_outside hp t k (r - p.g) he he' hout,
        Eventually.of_forall (fun z => ⟨fun _ => rfl, fun _ => ?_⟩)⟩
      rw [jump_fourth, if_neg ha, add_zero]
      rfl

#print axioms powerRow_jump

end CatalanCore.Uniform.Decay.Machine.RH.Beta
