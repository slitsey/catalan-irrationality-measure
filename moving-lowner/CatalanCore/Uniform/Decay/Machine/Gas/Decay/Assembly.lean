module

public import CatalanCore.Uniform.Decay.Machine.Gas.Curve
public import CatalanCore.Uniform.Decay.Machine.Gas.Harmonic
public import CatalanCore.Uniform.Decay.Machine.Trial

@[expose] public section
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine
open MeasureTheory Filter Topology CatalanCore.Decay.WeakGas CatalanCore.Decay.TheoremA
  CatalanCore.Decay.ComplexEnergy CatalanCore.Decay.SignedEnergy CatalanCore.Decay.Confluent

private theorem phi_bank_eq {ep : EP} (C : Curve ep) (k : Fin ep.nSp) (s : Site) :
    C.Φ k s = C.Φ k (s.1, 0, 0) + ep.bankField k s := by
  simp only [Curve.Φ, fieldPhi, EP.gasV, EP.image, EP.bankField, Species.stripInc,
    ↓reduceIte, Rat.cast_zero, zero_mul, add_zero]
  ring

/-- Assemble the decay estimate from the pointwise field identity. -/
theorem gas_decay_aux (ep : EP) (N : ℕ → Fin ep.nSp → ℕ) {α CN : ℝ}
    (hα : 0 < α) (hCN : 0 ≤ CN) (hN : ∀ n k, |(N n k : ℝ) - n * ep.T k| ≤ CN)
    (ρ : ℝ) (C : Curve ep) (hC : C.Solves ρ α CN)
    (hphi : ∀ k, ∃ F : Finset ℂ, ∀ z ∉ F, C.Φ k (z, 0, 0) - C.u k z = C.ℓ k) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ep.Z C.pt C.Γ N α n ρ ≤ Real.exp (-(C.D - ε) * (n : ℝ) ^ 2) := by
  classical
  have hae : ∀ k, ∀ᵐ s ∂(C.Γ k).measure,
      C.Φ k s - C.ℓ k = C.u k s.1 + ep.bankField k s := by
    intro k
    obtain ⟨F, hF⟩ := hphi k
    have hf : ∀ᵐ s ∂(C.Γ k).measure, s.1 ∉ F := by
      rw [ae_iff]
      simpa only [not_not] using (C.Γ k).measure_finite F
    filter_upwards [hf] with s hs
    have := hF s.1 hs
    rw [phi_bank_eq]
    linarith
  have hH2 : ∀ k, ∀ᵐ s ∂(C.Γ k).measure,
      C.ℓ k ≤ fieldPhi (ep.gasV C.pt) ep.chargeR ep.chargeR C.plane ep.image k s := by
    intro k
    filter_upwards [hae k, hC.inequality k] with s hs hi
    change C.ℓ k ≤ C.Φ k s
    linarith
  obtain ⟨θ, hθ, ht⟩ := hC.regular.tails
  have hH3 : ∃ θ > 0, ∀ k, Integrable (fun s =>
      Real.exp (-θ * (fieldPhi (ep.gasV C.pt) ep.chargeR ep.chargeR C.plane ep.image k s - C.ℓ k)) *
      ∏ p, (1 + ‖ep.image p k s‖) ^ defectBound ep.chargeR CN) (C.Γ k).measure := by
    refine ⟨θ, hθ, fun k => (ht k).congr ?_⟩
    filter_upwards [hae k] with s hs
    change _ = Real.exp (-θ * (C.Φ k s - C.ℓ k)) * _
    rw [hs]
  haveI : ∀ k, SigmaFinite (C.Γ k).measure := fun k =>
    sigmaFinite_of_pos_integrable (ht k) fun s =>
      mul_pos (Real.exp_pos _) (Finset.prod_pos fun p _ =>
        Real.rpow_pos_of_pos (by linarith [norm_nonneg (ep.image p k s)]) _)
  obtain ⟨b, A, hb, hA, hball⟩ := hC.regular.ball
  obtain ⟨R, hR⟩ := hC.regular.sites
  obtain ⟨d0, hd0, hclear⟩ := hC.regular.apart
  obtain ⟨C0, hC0, hcard⟩ := ep.sites_card C.pt
  have hmass : ∀ p k, (C.plane p k).real Set.univ = ep.T k := by
    intro p k
    have hmap : Measurable (fun z : ℂ => ep.image p k (z, 0, 0)) :=
      (ep.image_measurable p k).comp (by fun_prop)
    rw [Curve.plane, Measure.real, Measure.map_apply hmap MeasurableSet.univ]
    simpa only [Set.preimage_univ, Measure.real] using hC.equations.mass k
  have hyp : WeakHypConf (fun k => (C.Γ k).measure) ep.image ep.chargeR (ep.gasV C.pt)
      (ep.gasA ρ) C.plane ep.chargeR b A α ep.T C.ℓ C.dd N CN
      (ep.sites C.pt) (ep.confSites C.pt) (fun k => (C.Γ k).support) C0 R d0 :=
    { b_pos := hb, α_pos := hα, A_nonneg := hA, ball := hball
      neutral := fun p => by simp_rw [hmass]
      N_close := hN, CN_nonneg := hCN
      φ_meas := ep.image_measurable, V_meas := ep.gasV_measurable C.pt
      Γ_ae := fun k => (C.Γ k).measure_ae_support
      H2 := hH2, H3 := hH3, atoms_card := hcard, C0_nonneg := hC0
      atoms_bdd := hR, H4 := hC.regular.deficit, d0_pos := hd0, clear := hclear }
  obtain ⟨F, hF, hZ⟩ := ep.Z_le_partitionZConf C.pt C.Γ N α ρ
  intro ε hε
  let δ : ℝ := ε / (3 * (ep.nSp + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨c1, c2, c3, hz⟩ := Z_bound_conf (fun k => (C.Γ k).measure) ep.image ep.chargeR
    (ep.gasV C.pt) (ep.gasA ρ) C.plane ep.chargeR ep.T C.ℓ C.dd N
    (ep.sites C.pt) (ep.confSites C.pt) (fun k => (C.Γ k).support) hyp hδ
  have hε3 : 0 < ε / 3 := by positivity
  have ha : 0 ≤ ∑ k, |ep.T k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc : 0 ≤ (ep.nSp : ℝ) * CN := mul_nonneg (Nat.cast_nonneg _) hCN
  filter_upwards [hz, eventually_remainder_le c1 c2 c3 hε3,
    pow_le_exp_quad_eventually hF hε3 ha hc] with n hn hr hp
  have hm : ((∑ k, N n k : ℕ) : ℝ) ≤ (∑ k, |ep.T k|) * n + (ep.nSp : ℝ) * CN := by
    push_cast
    calc ∑ k, (N n k : ℝ) ≤ ∑ k, (|ep.T k| * n + CN) := Finset.sum_le_sum fun k _ => by
          have h1 := (abs_le.mp (hN n k)).2
          have h2 := mul_le_mul_of_nonneg_right (le_abs_self (ep.T k)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
          nlinarith
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]; simp
  have hd : (ep.nSp : ℝ) * δ ≤ ε / 3 := by
    have he : ((ep.nSp : ℝ) + 1) * δ = ε / 3 := by dsimp [δ]; field_simp
    nlinarith
  refine (hZ n).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (hp _ hm) (Real.exp_pos _).le) hn
    (partitionZConf_nonneg (by positivity) _ _ _ _ _ (fun _ _ => (Real.exp_pos _).le)
      (fun _ _ => (Real.exp_pos _).le) _ _ _) (by positivity)).trans ?_)
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [Fintype.card_fin] at *
  dsimp [Curve.D]
  nlinarith [sq_nonneg (n : ℝ), mul_le_mul_of_nonneg_right hd (sq_nonneg (n : ℝ))]

#print axioms gas_decay_aux
end CatalanCore.Uniform.Decay.Machine


