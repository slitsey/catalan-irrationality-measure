module

public import CatalanCore.Decay.SignedEnergy
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Theorem A (weak duality), the gas and its partition function (steps 3 to 5)

Vector species `k : κ`, planes `p : P`, signed charges `c p k`, maps `φ p k : X k → ℂ`, contour
measures `m k` on the weight spaces `X k`, continuum weights `W k` (the paper's `e^{-n V_k}`), atom
sets `Λ k` with atom weights `Wa k` (the paper's `e^{-n a_k}`), particle numbers `N k`.

* `interaction q u`: `∏_p ∏_{i ≠ i'} ‖u p i - u p i'‖ ^ (q p i q p i')` (the Coulomb-gas factor).
* `partitionZ`: `𝒵 = ∑_{S_k ⊆ Λ_k, |S_k| ≤ N_k} ∏ Wa ∫ ∏ W · interaction` (each atom at most once).
* `interaction_le`: the pointwise bound (steps 1 to 3), from `signed_plane_bound`.
* `partitionZ_le`: steps 4 and 5 (continuum volume and the atom product `∏ (1 + a/P)`).
-/

open MeasureTheory Set Real Filter CatalanCore.Zeta5.Energy CatalanCore.Decay.ComplexEnergy
  CatalanCore.Decay.SignedEnergy

namespace CatalanCore.Decay.WeakGas

/-! ### The interaction -/

/-- The Coulomb-gas interaction of a configuration of particles `i` with planar images `u p i` and
charges `q p i`: the product over planes and ordered pairs of `‖u p i - u p i'‖ ^ (q p i q p i')`. -/
noncomputable def interaction {P ι : Type*} [Fintype P] [Fintype ι] [DecidableEq ι]
    (q : P → ι → ℝ) (u : P → ι → ℂ) : ℝ :=
  ∏ p, ∏ i, ∏ i' ∈ Finset.univ.erase i, ‖u p i - u p i'‖ ^ (q p i * q p i')

lemma interaction_nonneg {P ι : Type*} [Fintype P] [Fintype ι] [DecidableEq ι]
    (q : P → ι → ℝ) (u : P → ι → ℂ) : 0 ≤ interaction q u :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
    Real.rpow_nonneg (norm_nonneg _) _

/-- The constant part of the plane bound (`signed_plane_bound`, without the defect term). -/
noncomputable def planeLog {ι J : Type*} [Fintype ι] [Fintype J] (q : ι → ℝ) (u : ι → ℂ)
    (ρ : J → Measure ℂ) (w : J → ℝ) (A α K ε : ℝ) : ℝ :=
  -(∑ i, q i ^ 2) * Real.log ε + 2 * K * ∑ i, q i * trialPot w ρ (u i)
    + 2 * K * ((∑ i, |q i|) * ((∑ j, |w j|) * (A * ε ^ α / α))) - K ^ 2 * trialEnergy w ρ

/-- The neutrality defect `δ = (∑ q)/K - τ(ℂ)` of a plane. -/
noncomputable def planeDefect {ι J : Type*} [Fintype ι] [Fintype J] (q : ι → ℝ)
    (ρ : J → Measure ℂ) (w : J → ℝ) (K : ℝ) : ℝ :=
  (∑ i, q i) / K - ∑ j, w j * (ρ j).real univ

/-- **Theorem A, pointwise bound (steps 1 to 3)**, all planes. -/
theorem interaction_le {P J ι : Type*} [Fintype P] [Fintype J] [Fintype ι] [DecidableEq ι]
    (q : P → ι → ℝ) (u : P → ι → ℂ) (ρ : P → J → Measure ℂ) [∀ p j, IsFiniteMeasure (ρ p j)]
    (w : P → J → ℝ) {b A α K ε : ℝ} (hb : 0 < b) (hρ : ∀ p j, BallMajA (ρ p j) b A α)
    (hK : 0 < K) (hε : 0 < ε)
    (hneg : ∀ p i i', i ≠ i' → q p i * q p i' < 0 → 2 * ε ≤ ‖u p i - u p i'‖) :
    interaction q u ≤
      Real.exp (∑ p, planeLog (q p) (u p) (ρ p) (w p) A α K ε) *
        (1 + b + ε + ∑ p, ∑ i, ‖u p i‖) ^
          (∑ p, K ^ 2 * planeDefect (q p) (ρ p) (w p) K ^ 2) := by
  classical
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 1 + b + ε + ∑ p, ∑ i, ‖u p i‖ := ⟨_, rfl⟩
  rw [← hRdef]
  have hSn : 0 ≤ ∑ p, ∑ i, ‖u p i‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR : 0 < R := by rw [hRdef]; linarith
  by_cases hz : ∃ p i i', i ≠ i' ∧ 0 < q p i * q p i' ∧ u p i = u p i'
  · obtain ⟨p, i, i', hne, hpos, heq⟩ := hz
    have h0 : interaction q u = 0 := by
      unfold interaction
      refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i'⟩) ?_
      rw [heq, sub_self, norm_zero]
      exact Real.zero_rpow hpos.ne'
    rw [h0]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hR.le _)
  · push_neg at hz
    have hfac : ∀ p i i', i ≠ i' → ‖u p i - u p i'‖ ^ (q p i * q p i') =
        Real.exp (q p i * q p i' * Real.log ‖u p i - u p i'‖) := by
      intro p i i' hne
      rcases lt_trichotomy (q p i * q p i') 0 with hlt | heq | hgt
      · have h2 := hneg p i i' hne hlt
        have hp : 0 < ‖u p i - u p i'‖ := by linarith
        rw [Real.rpow_def_of_pos hp]
        congr 1
        ring
      · rw [heq]; simp
      · have hd : u p i ≠ u p i' := hz p i i' hne hgt
        have hp : 0 < ‖u p i - u p i'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hd)
        rw [Real.rpow_def_of_pos hp]
        congr 1
        ring
    have hprod : interaction q u = Real.exp (∑ p, ∑ i, ∑ i' ∈ Finset.univ.erase i,
        q p i * q p i' * Real.log ‖u p i - u p i'‖) := by
      unfold interaction
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i' hi' => hfac p i i' (Finset.ne_of_mem_erase hi').symm
    have hplane : ∀ p, ∑ i, ∑ i' ∈ Finset.univ.erase i,
        q p i * q p i' * Real.log ‖u p i - u p i'‖ ≤
        planeLog (q p) (u p) (ρ p) (w p) A α K ε +
          K ^ 2 * planeDefect (q p) (ρ p) (w p) K ^ 2 * Real.log R := by
      intro p
      have htR : ∀ i, ‖u p i‖ + ε ≤ R := by
        intro i
        have h1 : ‖u p i‖ ≤ ∑ i', ‖u p i'‖ :=
          Finset.single_le_sum (f := fun i' => ‖u p i'‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_univ i)
        have h2 : ∑ i', ‖u p i'‖ ≤ ∑ p', ∑ i', ‖u p' i'‖ :=
          Finset.single_le_sum (f := fun p' => ∑ i', ‖u p' i'‖)
            (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ p)
        rw [hRdef]; linarith
      have hbR : b ≤ R := by rw [hRdef]; linarith
      exact signed_plane_bound (u p) (q p) (ρ p) (w p) (hρ p) hK hε hR hbR htR
        (fun i i' => hz p i i') (hneg p)
    rw [hprod]
    have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hplane p)
    have e : ∑ p, K ^ 2 * planeDefect (q p) (ρ p) (w p) K ^ 2 * Real.log R =
        Real.log R * ∑ p, K ^ 2 * planeDefect (q p) (ρ p) (w p) K ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [Finset.sum_add_distrib, e] at hsum
    calc _ ≤ Real.exp (∑ p, planeLog (q p) (u p) (ρ p) (w p) A α K ε +
          Real.log R * ∑ p, K ^ 2 * planeDefect (q p) (ρ p) (w p) K ^ 2) :=
          Real.exp_le_exp.mpr hsum
      _ = _ := by rw [Real.exp_add, Real.rpow_def_of_pos hR]

/-! ### Finite sums over particles -/

section Gas

universe u

variable {κ : Type} [Fintype κ] [DecidableEq κ] {X : κ → Type u}

/-- The particle type of a configuration with `M k` continuum points and the atom set `S k` for
each species `k`. -/
abbrev Part (X : κ → Type u) (M : κ → ℕ) (S : ∀ k, Finset (X k)) : Type u :=
  Σ k : κ, (Fin (M k) ⊕ ↥(S k))

/-- The point of `X k` carried by a particle. -/
def ptOf {M : κ → ℕ} {S : ∀ k, Finset (X k)} (x : ∀ k, Fin (M k) → X k) :
    (a : Part X M S) → X a.1
  | ⟨k, Sum.inl l⟩ => x k l
  | ⟨k, Sum.inr s⟩ => s.1

lemma sum_part {M N : κ → ℕ} {S : ∀ k, Finset (X k)} (h : ∀ k, M k + (S k).card = N k)
    (f : κ → ℝ) : ∑ a : Part X M S, f a.1 = ∑ k, (N k : ℝ) * f k := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sum_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe,
    nsmul_eq_mul]
  rw [← h k]
  push_cast
  ring

lemma prod_part {M : κ → ℕ} {S : ∀ k, Finset (X k)} (g : ∀ k, X k → ℝ)
    (x : ∀ k, Fin (M k) → X k) :
    ∏ a : Part X M S, g a.1 (ptOf x a) = ∏ k, ((∏ l, g k (x k l)) * ∏ s ∈ S k, g k s) := by
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fintype.prod_sum_type]
  exact congrArg₂ (· * ·) rfl (Finset.prod_coe_sort (S k) (g k))

/-! ### The partition function -/

open scoped Classical in
/-- The partition function `𝒵`.  Sum over occupied atom subsets `S k ⊆ Λ k` (`|S k| ≤ N k`, each
site at most once) of the atom weights times the integral over the remaining `N k - |S k|` continuum
points of the continuum weights times the interaction. -/
noncomputable def partitionZ {P : Type} [Fintype P] [∀ k, MeasurableSpace (X k)]
    (m : ∀ k, Measure (X k)) (φ : P → ∀ k, X k → ℂ) (c : P → κ → ℝ) (W Wa : ∀ k, X k → ℝ)
    (N : κ → ℕ) (Λ : ∀ k, Finset (X k)) : ℝ :=
  ∑ S ∈ Fintype.piFinset (fun k => (Λ k).powerset.filter (fun s => s.card ≤ N k)),
    (∏ k, ∏ s ∈ S k, Wa k s) *
      ∫ x : (∀ k, Fin (N k - (S k).card) → X k),
        (∏ k, ∏ l, W k (x k l)) *
          interaction (fun p (a : Part X (fun k => N k - (S k).card) S) => c p a.1)
            (fun p a => φ p a.1 (ptOf x a))
        ∂(Measure.pi fun k => Measure.pi fun _ => m k)

end Gas

end CatalanCore.Decay.WeakGas
