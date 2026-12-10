module

public import CatalanCore.Decay.Confluent.PlaneBound
public import CatalanCore.Decay.WeakCore

@[expose] public section

/-!
# Theorem A for lattice sites holding a confluent pair: the gas and its partition function

Extends `Decay/WeakGas` (`partitionZ`, each lattice site at most once) to lattice sites of a
confluent coset (jet order 1, capacity 2).  Nothing in `Decay/WeakGas`, `Decay/WeakCore` is edited.

* Occupancy.  A site `s` of species `k` has two *slots* `(s, false)` (first particle) and
  `(s, true)` (second particle, only on a confluent site `s ∈ Λc k`, only when the first slot is
  occupied).  `slotSites Λ Λc` is the set of slots, `Nested T` says a second slot is never occupied
  without its first, so an occupied set `T` of slots is exactly an occupancy `0, 1, 2` of each site.
* `interactionConf ε conf q u`: the Coulomb-gas factor of `WeakGas.interaction`, except that the pair
  factor of a confluent pair (`conf i i'`: two particles at one site) is `ε` in place of the
  distance (EP-SPEC 2.1, the same-site convention).
* `partitionZConf`: `𝒵` with the same-site convention.
* `partitionZConf_le`: the bound of `partitionZ_le`, with the atom product over the slots.

A confluent pair costs nothing beyond the diagonal term already in `logB`: the circle mean of two
coincident circles of radius `ε` is `log ε`, exactly the factor `ε^{2cc'}` of the convention
(`signed_plane_bound_conf`).
-/

open MeasureTheory Set Real Filter CatalanCore.Zeta5.Energy CatalanCore.Decay.ComplexEnergy
  CatalanCore.Decay.SignedEnergy CatalanCore.Decay.WeakGas

namespace CatalanCore.Decay.Confluent

/-! ### The interaction with confluent pairs -/

open scoped Classical in
/-- `WeakGas.interaction` with the factor `ε` in place of the distance for the pairs `conf i i'`. -/
noncomputable def interactionConf {P ι : Type*} [Fintype P] [Fintype ι] [DecidableEq ι]
    (ε : ℝ) (conf : ι → ι → Prop) (q : P → ι → ℝ) (u : P → ι → ℂ) : ℝ :=
  ∏ p, ∏ i, ∏ i' ∈ Finset.univ.erase i,
    (if conf i i' then ε else ‖u p i - u p i'‖) ^ (q p i * q p i')

open scoped Classical in
lemma interactionConf_nonneg {P ι : Type*} [Fintype P] [Fintype ι] [DecidableEq ι] {ε : ℝ}
    (hε : 0 ≤ ε) (conf : ι → ι → Prop) (q : P → ι → ℝ) (u : P → ι → ℂ) :
    0 ≤ interactionConf ε conf q u :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
    Real.rpow_nonneg (by split_ifs; exacts [hε, norm_nonneg _]) _

open scoped Classical in
/-- **Theorem A, pointwise bound (steps 1 to 3), all planes, with confluent pairs.**  The bound of
`WeakGas.interaction_le`, unchanged. -/
theorem interaction_le_conf {P J ι : Type*} [Fintype P] [Fintype J] [Fintype ι] [DecidableEq ι]
    (q : P → ι → ℝ) (u : P → ι → ℂ) (conf : ι → ι → Prop)
    (hconf : ∀ i i', conf i i' → i ≠ i' ∧ ∀ p, u p i = u p i')
    (ρ : P → J → Measure ℂ) [∀ p j, IsFiniteMeasure (ρ p j)]
    (w : P → J → ℝ) {b A α K ε : ℝ} (hb : 0 < b) (hρ : ∀ p j, BallMajA (ρ p j) b A α)
    (hK : 0 < K) (hε : 0 < ε)
    (hneg : ∀ p i i', i ≠ i' → ¬ conf i i' → q p i * q p i' < 0 → 2 * ε ≤ ‖u p i - u p i'‖) :
    interactionConf ε conf q u ≤
      Real.exp (∑ p, planeLog (q p) (u p) (ρ p) (w p) A α K ε) *
        (1 + b + ε + ∑ p, ∑ i, ‖u p i‖) ^
          (∑ p, K ^ 2 * planeDefect (q p) (ρ p) (w p) K ^ 2) := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 1 + b + ε + ∑ p, ∑ i, ‖u p i‖ := ⟨_, rfl⟩
  rw [← hRdef]
  have hSn : 0 ≤ ∑ p, ∑ i, ‖u p i‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR : 0 < R := by rw [hRdef]; linarith
  by_cases hz : ∃ p i i', i ≠ i' ∧ ¬ conf i i' ∧ 0 < q p i * q p i' ∧ u p i = u p i'
  · obtain ⟨p, i, i', hne, hnc, hpos, heq⟩ := hz
    have h0 : interactionConf ε conf q u = 0 := by
      unfold interactionConf
      refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i'⟩) ?_
      rw [if_neg hnc, heq, sub_self, norm_zero]
      exact Real.zero_rpow hpos.ne'
    rw [h0]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hR.le _)
  · push_neg at hz
    have hfac : ∀ p i i', i ≠ i' →
        (if conf i i' then ε else ‖u p i - u p i'‖) ^ (q p i * q p i') =
        Real.exp (q p i * q p i' * Real.log (if conf i i' then ε else ‖u p i - u p i'‖)) := by
      intro p i i' hne
      by_cases hc : conf i i'
      · rw [if_pos hc, Real.rpow_def_of_pos hε]
        congr 1
        ring
      rw [if_neg hc]
      rcases lt_trichotomy (q p i * q p i') 0 with hlt | heq | hgt
      · have h2 := hneg p i i' hne hc hlt
        have hp : 0 < ‖u p i - u p i'‖ := by linarith
        rw [Real.rpow_def_of_pos hp]
        congr 1
        ring
      · rw [heq]; simp
      · have hd : u p i ≠ u p i' := hz p i i' hne hc hgt
        have hp : 0 < ‖u p i - u p i'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hd)
        rw [Real.rpow_def_of_pos hp]
        congr 1
        ring
    have hprod : interactionConf ε conf q u = Real.exp (∑ p, ∑ i, ∑ i' ∈ Finset.univ.erase i,
        q p i * q p i' * Real.log (if conf i i' then ε else ‖u p i - u p i'‖)) := by
      unfold interactionConf
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i' hi' => hfac p i i' (Finset.ne_of_mem_erase hi').symm
    have hplane : ∀ p, ∑ i, ∑ i' ∈ Finset.univ.erase i,
        q p i * q p i' * Real.log (if conf i i' then ε else ‖u p i - u p i'‖) ≤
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
      exact signed_plane_bound_conf (u p) (q p) (ρ p) (w p) (hρ p) hK hε hR hbR htR
        conf (fun i i' h => ⟨(hconf i i' h).1, (hconf i i' h).2 p⟩)
        (fun i i' hne hnc hpos => hz p i i' hne hnc hpos) (hneg p)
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

/-! ### Slots, particles and the partition function -/

section Gas

universe u

variable {κ : Type} [Fintype κ] [DecidableEq κ] {X : κ → Type u}

open scoped Classical in
/-- The slots of the lattice `Λ` with confluent sites `Λc`: `(s, false)` for `s ∈ Λ` (first
particle), `(s, true)` for `s ∈ Λ ∩ Λc` (second particle of a confluent pair). -/
noncomputable def slotSites {Y : Type*} (Λ Λc : Finset Y) : Finset (Y × Bool) :=
  (Λ ×ˢ Finset.univ).filter (fun s => s.2 = false ∨ s.1 ∈ Λc)

lemma mem_slotSites {Y : Type*} {Λ Λc : Finset Y} {s : Y × Bool} :
    s ∈ slotSites Λ Λc ↔ s.1 ∈ Λ ∧ (s.2 = false ∨ s.1 ∈ Λc) := by
  classical
  unfold slotSites
  simp [Finset.mem_filter, Finset.mem_product]

/-- An occupied set of slots is nested: a second particle sits only on a site whose first slot is
occupied, so `T` is exactly an occupancy `0, 1, 2` of each site. -/
def Nested {Y : Type*} (T : Finset (Y × Bool)) : Prop :=
  ∀ s ∈ T, s.2 = true → (s.1, false) ∈ T

/-- The particle type of a configuration with `M k` continuum points and the occupied slots `T k`
for each species `k`. -/
abbrev PartC (X : κ → Type u) (M : κ → ℕ) (T : ∀ k, Finset (X k × Bool)) : Type u :=
  Σ k : κ, (Fin (M k) ⊕ ↥(T k))

/-- The point of `X k` carried by a particle (an atom sits at the site of its slot). -/
def ptOfC {M : κ → ℕ} {T : ∀ k, Finset (X k × Bool)} (x : ∀ k, Fin (M k) → X k) :
    (a : PartC X M T) → X a.1
  | ⟨k, Sum.inl l⟩ => x k l
  | ⟨k, Sum.inr s⟩ => s.1.1

/-- The confluent pairs: two distinct atoms of one species at the same site. -/
def confC {M : κ → ℕ} {T : ∀ k, Finset (X k × Bool)} (a a' : PartC X M T) : Prop :=
  a ≠ a' ∧ ∃ (k : κ) (s s' : ↥(T k)), a = ⟨k, Sum.inr s⟩ ∧ a' = ⟨k, Sum.inr s'⟩ ∧
    s.1.1 = s'.1.1

lemma confC_pts {P : Type} {M : κ → ℕ} {T : ∀ k, Finset (X k × Bool)}
    (φ : P → ∀ k, X k → ℂ) (x : ∀ k, Fin (M k) → X k) (a a' : PartC X M T) (h : confC a a') :
    a ≠ a' ∧ ∀ p, φ p a.1 (ptOfC x a) = φ p a'.1 (ptOfC x a') := by
  obtain ⟨hne, k, s, s', rfl, rfl, hs⟩ := h
  exact ⟨hne, fun p => by show φ p k s.1.1 = φ p k s'.1.1; rw [hs]⟩

lemma sum_partC {M N : κ → ℕ} {T : ∀ k, Finset (X k × Bool)} (h : ∀ k, M k + (T k).card = N k)
    (f : κ → ℝ) : ∑ a : PartC X M T, f a.1 = ∑ k, (N k : ℝ) * f k := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sum_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe,
    nsmul_eq_mul]
  rw [← h k]
  push_cast
  ring

lemma prod_partC {M : κ → ℕ} {T : ∀ k, Finset (X k × Bool)} (g : ∀ k, X k → ℝ)
    (x : ∀ k, Fin (M k) → X k) :
    ∏ a : PartC X M T, g a.1 (ptOfC x a) = ∏ k, ((∏ l, g k (x k l)) * ∏ s ∈ T k, g k s.1) := by
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fintype.prod_sum_type]
  exact congrArg₂ (· * ·) rfl (Finset.prod_coe_sort (T k) (fun s => g k s.1))

open scoped Classical in
/-- The partition function `𝒵` with lattice sites that may carry a confluent pair.  Sum over
nested occupied slot sets `T k ⊆ slotSites (Λ k) (Λc k)` (`|T k| ≤ N k`, so a site of `Λc k` holds
`0, 1` or `2` particles, a site of `Λ k \ Λc k` at most one) of the atom weights (one factor `Wa`
per particle) times the integral over the remaining `N k - |T k|` continuum points of the continuum
weights times `interactionConf ε confC`: two particles at one site take the factor `ε` in place of
their distance (EP-SPEC 2.1). -/
noncomputable def partitionZConf {P : Type} [Fintype P] [∀ k, MeasurableSpace (X k)]
    (ε : ℝ) (m : ∀ k, Measure (X k)) (φ : P → ∀ k, X k → ℂ) (c : P → κ → ℝ)
    (W Wa : ∀ k, X k → ℝ) (N : κ → ℕ) (Λ Λc : ∀ k, Finset (X k)) : ℝ :=
  ∑ T ∈ Fintype.piFinset (fun k => (slotSites (Λ k) (Λc k)).powerset.filter
      (fun t => t.card ≤ N k ∧ Nested t)),
    (∏ k, ∏ s ∈ T k, Wa k s.1) *
      ∫ x : (∀ k, Fin (N k - (T k).card) → X k),
        (∏ k, ∏ l, W k (x k l)) *
          interactionConf ε confC
            (fun p (a : PartC X (fun k => N k - (T k).card) T) => c p a.1)
            (fun p a => φ p a.1 (ptOfC x a))
        ∂(Measure.pi fun k => Measure.pi fun _ => m k)

end Gas

/-! ### The core bound -/

section Core

universe u

variable {κ : Type} [Fintype κ] [DecidableEq κ] {X : κ → Type u} {P J : Type} [Fintype P]
  [Fintype J]

open scoped Classical in
/-- **Theorem A, pointwise bound for a configuration (steps 1 to 3), confluent pairs.** -/
theorem integrand_le_conf {M N : κ → ℕ} {T : ∀ k, Finset (X k × Bool)}
    (hM : ∀ k, M k + (T k).card = N k)
    (c : P → κ → ℝ) (φ : P → ∀ k, X k → ℂ) (ρ : P → J → Measure ℂ)
    [∀ p j, IsFiniteMeasure (ρ p j)] (w : P → J → ℝ) {b A α K ε : ℝ} (hb : 0 < b)
    (hρ : ∀ p j, BallMajA (ρ p j) b A α) (hK : 0 < K) (hε : 0 < ε)
    (Sup : ∀ k, Set (X k))
    (hneg : ∀ p k l x y, x ∈ Sup k → y ∈ Sup l → c p k * c p l < 0 →
      2 * ε ≤ ‖φ p k x - φ p l y‖)
    (x : ∀ k, Fin (M k) → X k) (hx : ∀ k l, x k l ∈ Sup k)
    (hTa : ∀ k, ∀ s ∈ T k, s.1 ∈ Sup k) :
    interactionConf ε confC (fun p (a : PartC X M T) => c p a.1)
        (fun p a => φ p a.1 (ptOfC x a)) ≤
      Real.exp (logB c N ρ w A α K ε) * (1 + b + ε) ^ gammaDef c N ρ w K *
        ∏ a : PartC X M T, siteWt ρ w φ c K (gammaDef c N ρ w K) a.1 (ptOfC x a) := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = gammaDef c N ρ w K := ⟨_, rfl⟩
  rw [← hγ]
  have hγ0 : 0 ≤ γ := by
    rw [hγ]; exact Finset.sum_nonneg fun p _ => mul_nonneg (sq_nonneg K) (sq_nonneg _)
  have hmem : ∀ a : PartC X M T, ptOfC x a ∈ Sup a.1 := by
    rintro ⟨k, l | s⟩
    · exact hx k l
    · exact hTa k s.1 s.2
  have hI := interaction_le_conf (fun p (a : PartC X M T) => c p a.1)
    (fun p a => φ p a.1 (ptOfC x a)) confC (fun a a' h => confC_pts φ x a a' h)
    ρ w hb hρ hK hε (fun p a a' _ _ h => hneg p a.1 a'.1 _ _ (hmem a) (hmem a') h)
  have hsumq2 : ∀ p, ∑ a : PartC X M T, c p a.1 ^ 2 = ∑ k, (N k : ℝ) * c p k ^ 2 :=
    fun p => sum_partC hM (fun k => c p k ^ 2)
  have hsumabs : ∀ p, ∑ a : PartC X M T, |c p a.1| = ∑ k, (N k : ℝ) * |c p k| :=
    fun p => sum_partC hM (fun k => |c p k|)
  have hsumq : ∀ p, ∑ a : PartC X M T, c p a.1 = ∑ k, (N k : ℝ) * c p k :=
    fun p => sum_partC hM (fun k => c p k)
  have hpl : ∀ p, planeLog (fun a : PartC X M T => c p a.1) (fun a => φ p a.1 (ptOfC x a))
      (ρ p) (w p) A α K ε =
      (-(∑ k, (N k : ℝ) * c p k ^ 2) * Real.log ε
        + 2 * K * ((∑ k, (N k : ℝ) * |c p k|) * ((∑ j, |w p j|) * (A * ε ^ α / α)))
        - K ^ 2 * trialEnergy (w p) (ρ p)) +
      2 * K * ∑ a : PartC X M T, c p a.1 * trialPot (w p) (ρ p) (φ p a.1 (ptOfC x a)) := by
    intro p
    simp only [planeLog, hsumq2, hsumabs]
    ring
  have hsumLog : ∑ p, planeLog (fun a : PartC X M T => c p a.1) (fun a => φ p a.1 (ptOfC x a))
      (ρ p) (w p) A α K ε =
      logB c N ρ w A α K ε + ∑ a : PartC X M T, siteG ρ w φ c K a.1 (ptOfC x a) := by
    rw [Finset.sum_congr rfl (fun p _ => hpl p), Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) rfl ?_
    unfold siteG
    simp only [← Finset.mul_sum]
    rw [Finset.sum_comm]
  have hdef : ∑ p, K ^ 2 * planeDefect (fun a : PartC X M T => c p a.1) (ρ p) (w p) K ^ 2 = γ := by
    rw [hγ]
    unfold gammaDef
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold planeDefect
    rw [hsumq]
  rw [hsumLog, hdef] at hI
  have hbe : 0 ≤ b + ε := by linarith
  have hnn : ∀ p, 0 ≤ ∑ a : PartC X M T, ‖φ p a.1 (ptOfC x a)‖ := fun p =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hin : ∀ p, 1 + ∑ a : PartC X M T, ‖φ p a.1 (ptOfC x a)‖ ≤
      ∏ a : PartC X M T, (1 + ‖φ p a.1 (ptOfC x a)‖) := fun p => by
    have := one_add_sum_le_prod (Finset.univ : Finset (PartC X M T))
      (fun a => ‖φ p a.1 (ptOfC x a)‖) (fun _ => norm_nonneg _) (le_refl (0 : ℝ))
    simpa using this
  have hpa : 1 + (b + ε) + ∑ p, ∑ a : PartC X M T, ‖φ p a.1 (ptOfC x a)‖ ≤
      (1 + (b + ε)) * ∏ p, ∏ a : PartC X M T, (1 + ‖φ p a.1 (ptOfC x a)‖) :=
    calc _ ≤ (1 + (b + ε)) * ∏ p, (1 + ∑ a : PartC X M T, ‖φ p a.1 (ptOfC x a)‖) :=
          one_add_sum_le_prod Finset.univ (fun p => ∑ a : PartC X M T, ‖φ p a.1 (ptOfC x a)‖)
            hnn hbe
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun p _ => by linarith [hnn p]) (fun p _ => hin p))
          (by linarith)
  have hp0 : ∀ p, 0 ≤ ∏ a : PartC X M T, (1 + ‖φ p a.1 (ptOfC x a)‖) := fun p =>
    Finset.prod_nonneg fun a _ => by linarith [norm_nonneg (φ p a.1 (ptOfC x a))]
  have hR : (1 + b + ε + ∑ p, ∑ a : PartC X M T, ‖φ p a.1 (ptOfC x a)‖) ^ γ ≤
      (1 + b + ε) ^ γ * ∏ a : PartC X M T, ∏ p, (1 + ‖φ p a.1 (ptOfC x a)‖) ^ γ := by
    have hS0 : 0 ≤ ∑ p, ∑ a : PartC X M T, ‖φ p a.1 (ptOfC x a)‖ :=
      Finset.sum_nonneg fun p _ => hnn p
    have h1 : (1 + b + ε + ∑ p, ∑ a : PartC X M T, ‖φ p a.1 (ptOfC x a)‖) ^ γ ≤
        ((1 + (b + ε)) * ∏ p, ∏ a : PartC X M T, (1 + ‖φ p a.1 (ptOfC x a)‖)) ^ γ :=
      Real.rpow_le_rpow (by linarith) (by linarith [hpa]) hγ0
    refine h1.trans (le_of_eq ?_)
    have e1 : 1 + (b + ε) = 1 + b + ε := by ring
    rw [e1, Real.mul_rpow (by linarith) (Finset.prod_nonneg fun p _ => hp0 p)]
    congr 1
    calc (∏ p, ∏ a : PartC X M T, (1 + ‖φ p a.1 (ptOfC x a)‖)) ^ γ
        = ∏ p, (∏ a : PartC X M T, (1 + ‖φ p a.1 (ptOfC x a)‖)) ^ γ :=
          (Real.finsetProd_rpow _ _ (fun p _ => hp0 p) γ).symm
      _ = ∏ p, ∏ a : PartC X M T, (1 + ‖φ p a.1 (ptOfC x a)‖) ^ γ :=
          Finset.prod_congr rfl fun p _ =>
            (Real.finsetProd_rpow _ _ (fun a _ => by
              linarith [norm_nonneg (φ p a.1 (ptOfC x a))]) γ).symm
      _ = _ := Finset.prod_comm
  calc _ ≤ Real.exp (logB c N ρ w A α K ε + ∑ a : PartC X M T, siteG ρ w φ c K a.1 (ptOfC x a)) *
        (1 + b + ε + ∑ p, ∑ a : PartC X M T, ‖φ p a.1 (ptOfC x a)‖) ^ γ := hI
    _ ≤ Real.exp (logB c N ρ w A α K ε + ∑ a : PartC X M T, siteG ρ w φ c K a.1 (ptOfC x a)) *
        ((1 + b + ε) ^ γ * ∏ a : PartC X M T, ∏ p, (1 + ‖φ p a.1 (ptOfC x a)‖) ^ γ) :=
        mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le
    _ = _ := by
        unfold siteWt
        rw [Real.exp_add, Real.exp_sum, Finset.prod_mul_distrib]
        ring

open scoped Classical in
/-- One occupied-slot term of `𝒵` (confluent). -/
theorem term_le_conf [∀ k, MeasurableSpace (X k)] (m : ∀ k, Measure (X k))
    [∀ k, SigmaFinite (m k)]
    (c : P → κ → ℝ) (φ : P → ∀ k, X k → ℂ) (ρ : P → J → Measure ℂ)
    [∀ p j, IsFiniteMeasure (ρ p j)] (w : P → J → ℝ) {b A α K ε : ℝ} (hb : 0 < b)
    (hρ : ∀ p j, BallMajA (ρ p j) b A α) (hK : 0 < K) (hε : 0 < ε)
    (Sup : ∀ k, Set (X k))
    (hneg : ∀ p k l x y, x ∈ Sup k → y ∈ Sup l → c p k * c p l < 0 →
      2 * ε ≤ ‖φ p k x - φ p l y‖)
    (W Wa : ∀ k, X k → ℝ) (hW : ∀ k x, 0 ≤ W k x) (hWa : ∀ k x, 0 ≤ Wa k x)
    (N : κ → ℕ) (Pk : κ → ℝ)
    (hint : ∀ k, Integrable (fun x => W k x * siteWt ρ w φ c K (gammaDef c N ρ w K) k x) (m k))
    (hPk : ∀ k, ∫ x, W k x * siteWt ρ w φ c K (gammaDef c N ρ w K) k x ∂(m k) ≤ Pk k)
    (hΓ : ∀ k, ∀ᵐ z ∂(m k), z ∈ Sup k)
    (T : ∀ k, Finset (X k × Bool)) (hT : ∀ k, (T k).card ≤ N k)
    (hTa : ∀ k, ∀ s ∈ T k, s.1 ∈ Sup k) :
    (∏ k, ∏ s ∈ T k, Wa k s.1) *
      ∫ x : (∀ k, Fin (N k - (T k).card) → X k),
        (∏ k, ∏ l, W k (x k l)) *
          interactionConf ε confC
            (fun p (a : PartC X (fun k => N k - (T k).card) T) => c p a.1)
            (fun p a => φ p a.1 (ptOfC x a))
        ∂(Measure.pi fun k => Measure.pi fun _ => m k) ≤
    Real.exp (logB c N ρ w A α K ε) * (1 + b + ε) ^ gammaDef c N ρ w K *
      ∏ k, ((∏ s ∈ T k, (Wa k s.1 * siteWt ρ w φ c K (gammaDef c N ρ w K) k s.1)) *
        Pk k ^ (N k - (T k).card)) := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = gammaDef c N ρ w K := ⟨_, rfl⟩
  rw [← hγ] at hint hPk ⊢
  obtain ⟨Bq, hBq⟩ : ∃ Bq, Bq = Real.exp (logB c N ρ w A α K ε) * (1 + b + ε) ^ γ :=
    ⟨_, rfl⟩
  have hBq0 : 0 ≤ Bq := by
    rw [hBq]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _)
  rw [← hBq]
  obtain ⟨g, hg⟩ : ∃ g : ∀ k, X k → ℝ, ∀ k x, g k x = siteWt ρ w φ c K γ k x :=
    ⟨fun k x => siteWt ρ w φ c K γ k x, fun _ _ => rfl⟩
  have hg0 : ∀ k x, 0 ≤ g k x := fun k x => by rw [hg]; exact siteWt_nonneg _ _ _ _ _ _ _ _
  simp only [← hg] at hint hPk ⊢
  have hM : ∀ k, (N k - (T k).card) + (T k).card = N k := fun k => Nat.sub_add_cancel (hT k)
  have hdomint : Integrable (fun x : (∀ k, Fin (N k - (T k).card) → X k) =>
      ∏ k, ∏ l, (W k (x k l) * g k (x k l))) (Measure.pi fun k => Measure.pi fun _ => m k) :=
    Integrable.fintype_prod_dep (f := fun k (y : Fin (N k - (T k).card) → X k) =>
      ∏ l, (W k (y l) * g k (y l))) (fun k => Integrable.fintype_prod (f := fun _ z =>
        W k z * g k z) (fun _ => hint k))
  have hdom : ∫ x : (∀ k, Fin (N k - (T k).card) → X k),
      ∏ k, ∏ l, (W k (x k l) * g k (x k l)) ∂(Measure.pi fun k => Measure.pi fun _ => m k) =
      ∏ k, (∫ z, W k z * g k z ∂(m k)) ^ (N k - (T k).card) := by
    rw [integral_fintype_prod_eq_prod (f := fun k (y : Fin (N k - (T k).card) → X k) =>
      ∏ l, (W k (y l) * g k (y l)))]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [integral_fintype_prod_eq_pow (f := fun z => W k z * g k z), Fintype.card_fin]
  have hae : ∀ᵐ x ∂(Measure.pi fun k => Measure.pi fun _ : Fin (N k - (T k).card) => m k),
      ∀ k l, x k l ∈ Sup k := by
    rw [ae_all_iff]
    intro k
    have h1 : ∀ᵐ y ∂(Measure.pi fun _ : Fin (N k - (T k).card) => m k), ∀ l, y l ∈ Sup k := by
      rw [ae_all_iff]
      intro l
      exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin (N k - (T k).card) => m k) l).ae
        (p := fun z => z ∈ Sup k) (hΓ k)
    exact (Measure.quasiMeasurePreserving_eval
      (fun k => Measure.pi fun _ : Fin (N k - (T k).card) => m k) k).ae
      (p := fun y => ∀ l, y l ∈ Sup k) h1
  have hpt : ∀ᵐ x ∂(Measure.pi fun k => Measure.pi fun _ : Fin (N k - (T k).card) => m k),
      (∏ k, ∏ l, W k (x k l)) *
          interactionConf ε confC
            (fun p (a : PartC X (fun k => N k - (T k).card) T) => c p a.1)
            (fun p a => φ p a.1 (ptOfC x a)) ≤
        (Bq * ∏ k, ∏ s ∈ T k, g k s.1) * ∏ k, ∏ l, (W k (x k l) * g k (x k l)) := by
    filter_upwards [hae] with x hx
    have h1 := integrand_le_conf (T := T) hM c φ ρ w hb hρ hK hε Sup hneg x hx hTa
    rw [← hγ, ← hBq] at h1
    simp only [← hg] at h1
    rw [prod_partC (T := T) g x] at h1
    have hW0 : 0 ≤ ∏ k, ∏ l, W k (x k l) :=
      Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun l _ => hW k (x k l)
    have h2 := mul_le_mul_of_nonneg_left h1 hW0
    refine h2.trans (le_of_eq ?_)
    simp only [Finset.prod_mul_distrib]
    ring
  have hF0 : ∀ x : (∀ k, Fin (N k - (T k).card) → X k),
      0 ≤ (∏ k, ∏ l, W k (x k l)) *
          interactionConf ε confC
            (fun p (a : PartC X (fun k => N k - (T k).card) T) => c p a.1)
            (fun p a => φ p a.1 (ptOfC x a)) := fun x =>
    mul_nonneg (Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun l _ => hW k (x k l))
      (interactionConf_nonneg hε.le _ _ _)
  have hmono := integral_mono_of_nonneg (μ := Measure.pi fun k => Measure.pi fun _ => m k)
    (Filter.Eventually.of_forall hF0) (hdomint.const_mul (Bq * ∏ k, ∏ s ∈ T k, g k s.1))
    hpt
  rw [integral_const_mul, hdom] at hmono
  have hI0 : ∀ k, 0 ≤ ∫ z, W k z * g k z ∂(m k) := fun k =>
    integral_nonneg fun z => mul_nonneg (hW k z) (hg0 k z)
  have hgp : 0 ≤ ∏ k, ∏ s ∈ T k, g k s.1 :=
    Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun s _ => hg0 k s.1
  have hWp : 0 ≤ ∏ k, ∏ s ∈ T k, Wa k s.1 :=
    Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun s _ => hWa k s.1
  have hprodle : ∏ k, (∫ z, W k z * g k z ∂(m k)) ^ (N k - (T k).card) ≤
      ∏ k, Pk k ^ (N k - (T k).card) :=
    Finset.prod_le_prod₀ (fun k _ => pow_nonneg (hI0 k) _)
      (fun k _ => pow_le_pow_left₀ (hI0 k) (hPk k) _)
  calc _ ≤ (∏ k, ∏ s ∈ T k, Wa k s.1) * ((Bq * ∏ k, ∏ s ∈ T k, g k s.1) *
          ∏ k, Pk k ^ (N k - (T k).card)) :=
        mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left hprodle
          (mul_nonneg hBq0 hgp))) hWp
    _ = Bq * ∏ k, ((∏ s ∈ T k, (Wa k s.1 * g k s.1)) * Pk k ^ (N k - (T k).card)) := by
        simp only [Finset.prod_mul_distrib]
        ring

open scoped Classical in
/-- **Theorem A, the partition-function bound with confluent pairs (steps 3 to 5).**  The bound of
`WeakGas.partitionZ_le`, with the atom product over the slots `slotSites (Λ k) (Λc k)`: a confluent
site contributes the factor `1 + x` twice, `x = Wa siteWt / Pk`. -/
theorem partitionZConf_le [∀ k, MeasurableSpace (X k)] (m : ∀ k, Measure (X k))
    [∀ k, SigmaFinite (m k)]
    (c : P → κ → ℝ) (φ : P → ∀ k, X k → ℂ) (ρ : P → J → Measure ℂ)
    [∀ p j, IsFiniteMeasure (ρ p j)] (w : P → J → ℝ) {b A α K ε : ℝ} (hb : 0 < b)
    (hρ : ∀ p j, BallMajA (ρ p j) b A α) (hK : 0 < K) (hε : 0 < ε)
    (Sup : ∀ k, Set (X k))
    (hneg : ∀ p k l x y, x ∈ Sup k → y ∈ Sup l → c p k * c p l < 0 →
      2 * ε ≤ ‖φ p k x - φ p l y‖)
    (W Wa : ∀ k, X k → ℝ) (hW : ∀ k x, 0 ≤ W k x) (hWa : ∀ k x, 0 ≤ Wa k x)
    (N : κ → ℕ) (Λ Λc : ∀ k, Finset (X k)) (hΛ : ∀ k, ∀ s ∈ Λ k, s ∈ Sup k)
    (hΓ : ∀ k, ∀ᵐ z ∂(m k), z ∈ Sup k) (Pk : κ → ℝ) (hP0 : ∀ k, 0 < Pk k)
    (hint : ∀ k, Integrable (fun x => W k x * siteWt ρ w φ c K (gammaDef c N ρ w K) k x) (m k))
    (hPk : ∀ k, ∫ x, W k x * siteWt ρ w φ c K (gammaDef c N ρ w K) k x ∂(m k) ≤ Pk k) :
    partitionZConf ε m φ c W Wa N Λ Λc ≤
      Real.exp (logB c N ρ w A α K ε) * (1 + b + ε) ^ gammaDef c N ρ w K *
        ∏ k, (Pk k ^ N k * ∏ s ∈ slotSites (Λ k) (Λc k),
          (1 + Wa k s.1 * siteWt ρ w φ c K (gammaDef c N ρ w K) k s.1 / Pk k)) := by
  obtain ⟨Bq, hBq⟩ : ∃ Bq, Bq = Real.exp (logB c N ρ w A α K ε) *
      (1 + b + ε) ^ gammaDef c N ρ w K := ⟨_, rfl⟩
  have hBq0 : 0 ≤ Bq := by
    rw [hBq]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _)
  rw [← hBq]
  unfold partitionZConf
  calc _ ≤ ∑ T ∈ Fintype.piFinset (fun k => (slotSites (Λ k) (Λc k)).powerset.filter
          (fun t => t.card ≤ N k ∧ Nested t)),
        Bq * ∏ k, ((∏ s ∈ T k, (Wa k s.1 * siteWt ρ w φ c K (gammaDef c N ρ w K) k s.1)) *
          Pk k ^ (N k - (T k).card)) := by
        refine Finset.sum_le_sum fun T hTm => ?_
        have hT' : ∀ k, (T k).card ≤ N k := fun k =>
          (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hTm k)).2.1
        have hTa : ∀ k, ∀ s ∈ T k, s.1 ∈ Sup k := fun k s hs => hΛ k s.1
          (mem_slotSites.mp (Finset.mem_powerset.mp
            (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hTm k)).1 hs)).1
        have := term_le_conf m c φ ρ w hb hρ hK hε Sup hneg W Wa hW hWa N Pk hint hPk hΓ T hT' hTa
        rw [← hBq] at this
        exact this
    _ = Bq * ∏ k, ∑ T ∈ (slotSites (Λ k) (Λc k)).powerset.filter
          (fun t => t.card ≤ N k ∧ Nested t),
          ((∏ s ∈ T, (Wa k s.1 * siteWt ρ w φ c K (gammaDef c N ρ w K) k s.1)) *
            Pk k ^ (N k - T.card)) := by
        rw [← Finset.mul_sum, Finset.prod_univ_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
          (fun k _ => Finset.sum_nonneg fun T _ => mul_nonneg (Finset.prod_nonneg
            fun s _ => mul_nonneg (hWa k s.1) (siteWt_nonneg _ _ _ _ _ _ _ _))
            (pow_nonneg (hP0 k).le _))
          (fun k _ => ?_)) hBq0
        refine le_trans ?_ (atom_sum_le (slotSites (Λ k) (Λc k))
          (fun s => Wa k s.1 * siteWt ρ w φ c K (gammaDef c N ρ w K) k s.1)
          (fun s => mul_nonneg (hWa k s.1) (siteWt_nonneg _ _ _ _ _ _ _ _)) (hP0 k) (N k))
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun T _ _ => mul_nonneg
          (Finset.prod_nonneg fun s _ => mul_nonneg (hWa k s.1)
            (siteWt_nonneg _ _ _ _ _ _ _ _)) (pow_nonneg (hP0 k).le _))
        intro T hT
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT).1,
          (Finset.mem_filter.mp hT).2.1⟩

end Core

end CatalanCore.Decay.Confluent
