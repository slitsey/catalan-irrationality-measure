module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PolynomialLast
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.UniqueJump

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set Matrix

theorem firstColumns_jump {P : ℂ → ℂ} (hP : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ P z)
    {a : ℝ} (hn : a ≠ -1) (h1 : a ≠ 1) :
    ∃ F : ℂ → Fin 2 → ℂ, AnalyticAt ℂ F (a : ℂ) ∧ ∀ᶠ z in 𝓝 (a : ℂ),
      (0 < z.im → firstColumns P z = F z) ∧
      (z.im < 0 →
        ![if a < -1 then firstColumns P z 0 else if a < 1 then firstColumns P z 1 else firstColumns P z 0,
          if a < -1 then firstColumns P z 1 else if a < 1 then firstColumns P z 0 else firstColumns P z 1] = F z) := by
  by_cases ha : a < -1
  · obtain ⟨F, hF, hrel⟩ := firstColumns_negative hP ha
    refine ⟨F, hF, Eventually.of_forall (fun z => ⟨(hrel z).1, ?_⟩)⟩
    intro hi
    simpa [ha, firstColumns] using (hrel z).2 hi
  · by_cases hb : a < 1
    · obtain ⟨F, hF, hrel⟩ := firstColumns_cut hP ⟨lt_of_le_of_ne (not_lt.mp ha) (Ne.symm hn), hb⟩
      refine ⟨F, hF, Eventually.of_forall (fun z => ⟨(hrel z).1, ?_⟩)⟩
      intro hi
      simpa only [if_neg ha, if_pos hb] using (hrel z).2 hi
    · have hx : 1 < a := lt_of_le_of_ne (not_lt.mp hb) (Ne.symm h1)
      refine ⟨firstColumns P, analyticAt_firstColumns_positive hP hx, Eventually.of_forall (fun z => ⟨fun _ => rfl, fun _ => ?_⟩)⟩
      simp [ha, hb, firstColumns]

noncomputable def polynomialRow {p : Tuple} (t k : ℂ) (x : Fin p.n → ℂ) (z : ℂ) : Fin 4 → ℂ :=
  ![(branchPolynomial x).eval (z₂ z), (branchPolynomial x).eval (z₁ z),
    polynomialCauchy t k x z, polynomialLast t k x z]

theorem polynomialRow_holo {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ) :
    DifferentiableOn ℂ (polynomialRow t k x) {z | z.im ≠ 0} := by
  apply differentiableOn_pi.mpr
  intro i
  fin_cases i
  · exact (branchPolynomial x).differentiable.comp_differentiableOn differentiableOn_z₂
  · exact (branchPolynomial x).differentiable.comp_differentiableOn differentiableOn_z₁
  · exact polynomialCauchy_holo hp t k x
  · exact polynomialLast_holo hp t k x

theorem polynomialRow_jump {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ)
    (a : ℝ) (hn : a ≠ -1) (h0 : a ≠ 0) (h1 : a ≠ 1) :
    ∃ F : ℂ → Fin 4 → ℂ, AnalyticAt ℂ F (a : ℂ) ∧ ∀ᶠ z in 𝓝 (a : ℂ),
      (0 < z.im → polynomialRow t k x z = F z) ∧
      (z.im < 0 → polynomialRow t k x z ᵥ* jump p t k a z = F z) := by
  obtain ⟨G, hG, hrelG⟩ := firstColumns_jump (P := (branchPolynomial x).eval)
    (fun z _ => (branchPolynomial x).differentiable.analyticAt z) hn h1
  obtain ⟨H, hH, hrelH⟩ := polynomialCauchy_jump hp t k x hn h0 h1
  obtain ⟨K, hK, hrelK⟩ := polynomialLast_jump hp t k x h0 h1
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
    · exact congrFun hg 0
    · exact congrFun hg 1
    · exact hzH.1 hi
    · exact hzK.1 hi
  · intro hi
    have hg := hzG.2 hi
    funext i
    fin_cases i
    · change (polynomialRow t k x z ᵥ* jump p t k a z) 0 = G z 0
      rw [(jump_first_two p t k a z _).1]
      exact congrFun hg 0
    · change (polynomialRow t k x z ᵥ* jump p t k a z) 1 = G z 1
      rw [(jump_first_two p t k a z _).2]
      exact congrFun hg 1
    · have heq : (polynomialRow t k x z ᵥ* jump p t k a z) 2 =
          (polynomialRowThree t k x z ᵥ* jump p t k a z) 2 := by
        simp only [jump_third]
        rfl
      exact heq.trans (hzH.2 hi)
    · change (polynomialRow t k x z ᵥ* jump p t k a z) 3 = K z
      rw [jump_fourth]
      exact hzK.2 hi

#print axioms polynomialRow_jump

end CatalanCore.Uniform.Decay.Machine.RH.Beta
