module

public import CatalanCore.Decay.WeakDecay
public import CatalanCore.Uniform.NV.Mech.DerivativeFamily

@[expose] public section

/-!# DF01: the decay consumer interface (target predicate and its producers' entry)

`DecayBound` is the one predicate every decay producer concludes: scaled decay on the complex
disc (the primary form; the real disc is its restriction, `DecayBound.toReal`).
-/
namespace CatalanCore.Uniform.Decay.Machine
open Filter Polynomial CatalanCore.Uniform CatalanCore.Decay.TheoremA CatalanCore.Decay.WeakGas

private theorem exp_rad_le (ρ ρ' ε s : ℝ) (hρ : ρ ≤ ρ') (hs : 0 ≤ s) :
    Real.exp (-(ρ' + ε) * s) ≤ Real.exp (-(ρ + ε) * s) :=
  Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.2 hρ) hs])

private theorem exp_bd_le (D D' ε t : ℝ) (hD : D' ≤ D) (ht : 0 ≤ t) :
    Real.exp (-(D - ε) * t) ≤ Real.exp (-(D' - ε) * t) :=
  Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.2 hD) ht])

/-- The target predicate: scaled decay `exp (-(D - ε) scale ^ d)` on the complex disc of radius
`exp (-(ρ + ε) scale)` around the constant. -/
abbrev DecayBound (Fam : PolyFamily) (scale : Fam.ι → ℕ) (d : ℕ) (D ρ : ℝ) : Prop :=
  HasComplexScaledDecay Fam scale d D ρ

/-- Public restatement of the complex-to-real restriction. -/
theorem DecayBound.toReal {Fam : PolyFamily} {scale : Fam.ι → ℕ} {d : ℕ} {D ρ : ℝ}
    (h : DecayBound Fam scale d D ρ) : HasScaledDecayD Fam scale d D ρ := by
  intro ε hε
  obtain ⟨R0, hR0⟩ := h ε hε
  refine ⟨R0, ?_⟩
  intro i hi hiLarge u hu
  have hz : ‖((Fam.const + u : ℝ) : ℂ) - (Fam.const : ℂ)‖ ≤
      Real.exp (-(ρ + ε) * (scale i : ℝ)) := by
    rw [← Complex.ofReal_sub, add_sub_cancel_left, Complex.norm_real]
    exact hu
  have hEval : ((Fam.evalR i (Fam.const + u) : ℝ) : ℂ) =
      ((Fam.Q i).map (algebraMap ℚ ℂ)).eval ((Fam.const + u : ℝ) : ℂ) := by
    rw [PolyFamily.evalR, aeval_def, eval_map]
    exact algHom_eval₂_algebraMap _ (IsScalarTower.toAlgHom ℚ ℝ ℂ) _
  have hbound := hR0 i hi hiLarge _ hz
  rw [← hEval, Complex.norm_real] at hbound
  exact hbound

/-- Monotone in the rate (smaller `D`) and in the radius rate (larger `ρ`). -/
theorem DecayBound.mono {Fam : PolyFamily} {scale : Fam.ι → ℕ} {d : ℕ} {D D' ρ ρ' : ℝ}
    (h : DecayBound Fam scale d D ρ) (hD : D' ≤ D) (hρ : ρ ≤ ρ') :
    DecayBound Fam scale d D' ρ' := by
  intro ε hε
  obtain ⟨R, hR⟩ := h ε hε
  refine ⟨R, fun i hi hr z hz => ?_⟩
  have hs : (0 : ℝ) ≤ (scale i : ℝ) := Nat.cast_nonneg _
  exact (hR i hi hr z (hz.trans (exp_rad_le ρ ρ' ε _ hρ hs))).trans
    (exp_bd_le D D' ε _ hD (pow_nonneg hs d))

/-- Real version of `DecayBound.mono` (no `mono` existed for `HasScaledDecayD`). -/
theorem hasScaledDecayD_mono {Fam : PolyFamily}
    {scale : Fam.ι → ℕ} {d : ℕ} {D D' ρ ρ' : ℝ}
    (h : HasScaledDecayD Fam scale d D ρ) (hD : D' ≤ D) (hρ : ρ ≤ ρ') :
    HasScaledDecayD Fam scale d D' ρ' := by
  intro ε hε
  obtain ⟨R, hR⟩ := h ε hε
  refine ⟨R, fun i hi hr t ht => ?_⟩
  have hs : (0 : ℝ) ≤ (scale i : ℝ) := Nat.cast_nonneg _
  exact (hR i hi hr t (ht.trans (exp_rad_le ρ ρ' ε _ hρ hs))).trans
    (exp_bd_le D D' ε _ hD (pow_nonneg hs d))

/-- Real disc, general degree `d`: generalises `hasScaledDecayD_of_uniform` (`d = 2`). -/
theorem hasScaledDecayD_of_uniformD (Fam : PolyFamily) (scale : Fam.ι → ℕ) (d : ℕ)
    {ρ D : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ u : Fam.ι × ℝ,
      (Fam.Adm u.1 ∧ scale u.1 = n ∧ |u.2| ≤ Real.exp (-ρ * (n : ℝ))) →
        ‖Fam.evalR u.1 (Fam.const + u.2)‖ ≤ Real.exp (-(D - ε) * (n : ℝ) ^ d)) :
    HasScaledDecayD Fam scale d D ρ := by
  intro ε hε
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp (h ε hε)
  refine ⟨R0, fun i hi hR t ht => ?_⟩
  have hs : (0 : ℝ) ≤ (scale i : ℝ) := Nat.cast_nonneg _
  have ht' : |t| ≤ Real.exp (-ρ * (scale i : ℝ)) :=
    ht.trans (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hε.le hs]))
  have := hR0 (scale i) hR (i, t) ⟨hi, rfl, ht'⟩
  simpa [Real.norm_eq_abs] using this

/-- Complex disc, general degree `d`: the entry point of every producer. -/
theorem decayBound_of_uniform (Fam : PolyFamily) (scale : Fam.ι → ℕ) (d : ℕ) {ρ D : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ u : Fam.ι × ℂ,
      (Fam.Adm u.1 ∧ scale u.1 = n ∧ ‖u.2 - (Fam.const : ℂ)‖ ≤ Real.exp (-ρ * (n : ℝ))) →
        ‖((Fam.Q u.1).map (algebraMap ℚ ℂ)).eval u.2‖ ≤
          Real.exp (-(D - ε) * (n : ℝ) ^ d)) :
    DecayBound Fam scale d D ρ := by
  intro ε hε
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp (h ε hε)
  refine ⟨R0, fun i hi hR z hz => ?_⟩
  have hs : (0 : ℝ) ≤ (scale i : ℝ) := Nat.cast_nonneg _
  have hz' : ‖z - (Fam.const : ℂ)‖ ≤ Real.exp (-ρ * (scale i : ℝ)) :=
    hz.trans (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hε.le hs]))
  exact hR0 (scale i) hR (i, z) ⟨hi, rfl, hz'⟩

/-- Theorem A (weak duality) as a `DecayBound`: the hypotheses of
`hasScaledDecayD_of_weak_duality`, with `hREP` over the complex disc. -/
theorem decayBound_of_weak_duality {κ P J : Type} [Fintype κ] [DecidableEq κ] [Fintype P]
    [Fintype J] {X : κ → Type*} [∀ k, MeasurableSpace (X k)]
    (m : ∀ k, MeasureTheory.Measure (X k)) [∀ k, MeasureTheory.SigmaFinite (m k)]
    (φ : P → ∀ k, X k → ℂ) (cc : P → κ → ℝ) (V a : ∀ k, X k → ℝ)
    (ρ : P → J → MeasureTheory.Measure ℂ) [∀ p j, MeasureTheory.IsFiniteMeasure (ρ p j)]
    (w : P → J → ℝ) {b A α : ℝ} (T ℓ d : κ → ℝ) (N : ℕ → κ → ℕ) {CN : ℝ}
    (Λ : ℕ → ∀ k, Finset (X k)) {C0 RΛ d0 : ℝ}
    (hyp : WeakHyp m φ cc V a ρ w b A α T ℓ d N CN Λ C0 RΛ d0)
    (Fam : PolyFamily) (scale : Fam.ι → ℕ) (c : ℝ) (κn An : ℕ → ℝ) (κ0 : ℝ)
    (hκ : ∀ η > 0, ∀ᶠ n : ℕ in atTop, κn n ≤ κ0 + η)
    (hA : ∀ η > 0, ∀ᶠ n : ℕ in atTop, An n ≤ Real.exp (η * (n : ℝ) ^ 2))
    (hA0 : ∀ n, 0 ≤ An n)
    (hREP : ∀ (n : ℕ) (u : Fam.ι × ℂ),
      (Fam.Adm u.1 ∧ scale u.1 = n ∧ ‖u.2 - (Fam.const : ℂ)‖ ≤ Real.exp (-c * (n : ℝ))) →
        ‖((Fam.Q u.1).map (algebraMap ℚ ℂ)).eval u.2‖ ≤
          Real.exp (κn n * (n : ℝ) ^ 2) * An n *
          partitionZ m φ cc (fun k x => Real.exp (-(n : ℝ) * V k x))
            (fun k x => Real.exp (-(n : ℝ) * a k x)) (N n) (Λ n)) :
    DecayBound Fam scale 2 (dualValue T ℓ d (Qval w ρ) - κ0) c := by
  refine decayBound_of_uniform Fam scale 2 ?_
  intro ε hε
  have := weak_duality_vector m φ cc V a ρ w T ℓ d N Λ hyp
    (fun _ (u : Fam.ι × ℂ) => ‖((Fam.Q u.1).map (algebraMap ℚ ℂ)).eval u.2‖)
    (fun n (u : Fam.ι × ℂ) => Fam.Adm u.1 ∧ scale u.1 = n ∧
      ‖u.2 - (Fam.const : ℂ)‖ ≤ Real.exp (-c * (n : ℝ)))
    κn An κ0 hκ hA hA0
    (fun n u hu => by rw [norm_norm]; exact hREP n u hu) ε hε
  refine this.mono fun n hn u hu => ?_
  have := hn u hu
  rwa [norm_norm] at this

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.DecayBound.toReal
#print axioms CatalanCore.Uniform.Decay.Machine.DecayBound.mono
#print axioms CatalanCore.Uniform.Decay.Machine.hasScaledDecayD_mono
#print axioms CatalanCore.Uniform.Decay.Machine.hasScaledDecayD_of_uniformD
#print axioms CatalanCore.Uniform.Decay.Machine.decayBound_of_uniform
#print axioms CatalanCore.Uniform.Decay.Machine.decayBound_of_weak_duality
