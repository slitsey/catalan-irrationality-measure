/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license.
Adapted from TauCeti/Topology/ContinuousMap/Ascoli.lean,
TauCeti/Analysis/Complex/HolomorphicFunctions/NormalFamilies.lean, and
TauCeti/Analysis/Complex/HolomorphicFunctions/Montel/Basic.lean.
Only the one-variable results and their Mathlib dependencies are used.
-/
module

public import Mathlib

@[expose] public section

open Filter Metric Set Topology

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitProof

variable {X Y : Type*} [TopologicalSpace X]

theorem isCompact_closure_range [UniformSpace Y]
    {ι : Type*} {f : ι → C(X, Y)} (hf : Equicontinuous fun i ↦ ⇑(f i))
    (hfpt : ∀ x, ∃ Q, IsCompact Q ∧ ∀ i, f i x ∈ Q) : IsCompact (closure (range f)) := by
  choose Q hQ hfQ using hfpt
  set P : Set (X → Y) := closure (range fun i ↦ ⇑(f i))
  have hPeq : P.Equicontinuous := by
    refine Set.Equicontinuous.closure ?_
    rw [Set.Equicontinuous, ← comp_rangeSplitting (fun i ↦ ⇑(f i))]
    exact hf.comp (rangeSplitting _)
  have hP : IsCompact P :=
    (isCompact_univ_pi fun x ↦ (hQ x).closure).of_isClosed_subset isClosed_closure
      (closure_minimal (range_subset_iff.2 fun i x _ ↦ subset_closure (hfQ x i))
        (isClosed_set_pi fun x _ ↦ isClosed_closure))
  set S : Set C(X, Y) := {g | ⇑g ∈ P}
  have hS : IsCompact S := by
    have himage : ContinuousMap.toFun '' S = P :=
      Subset.antisymm (image_subset_iff.2 fun _ hg ↦ hg)
        fun p hp ↦ ⟨⟨p, hPeq.continuous_of_mem hp⟩, hp, rfl⟩
    exact ArzelaAscoli.isCompact_of_equicontinuous S (himage ▸ hP)
      (hPeq.comp fun g : S ↦ (⟨⇑(g : C(X, Y)), g.property⟩ : P))
  exact hS.of_isClosed_subset isClosed_closure (closure_minimal
    (range_subset_iff.2 fun i ↦ subset_closure (mem_range_self i))
    (isClosed_closure.preimage (continuous_pi continuous_eval_const)))

theorem ascoli [LocallyCompactSpace X] [SecondCountableTopology X]
    [UniformSpace Y] [Filter.IsCountablyGenerated (uniformity Y)] {u : ℕ → X → Y}
    {U : Set X} (hequi : EquicontinuousOn u U) (hU : IsOpen U)
    (hQ : ∀ x ∈ U, ∃ Q, IsCompact Q ∧ ∀ n, u n x ∈ Q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → Y,
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop U := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  set f : ℕ → C(U, Y) := fun n ↦ ⟨U.domRestrict (u n), (hequi.continuousOn n).domRestrict⟩
  obtain ⟨a, -, φ, hφ, hconv⟩ := (isCompact_closure_range (f := f)
    ((equicontinuous_restrict_iff _).2 hequi) fun x ↦ hQ x x.property).tendsto_subseq
    fun n ↦ subset_closure (mem_range_self n)
  refine ⟨φ, hφ, Function.extend Subtype.val a (u 0), ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe,
    Function.extend_comp Subtype.val_injective]
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hconv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A compact-set norm bound, uniform over the sequence. -/
def LocallyBounded (F : ℕ → ℂ → E) (U : Set ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∃ C : ℝ, ∀ n, ∀ z ∈ K, ‖F n z‖ ≤ C

theorem equicontinuousOn_of_locallyBounded {U : Set ℂ} {F : ℕ → ℂ → E}
    (hb : LocallyBounded F U) (hU : IsOpen U)
    (hF : ∀ n, DifferentiableOn ℂ (F n) U) : EquicontinuousOn F U := by
  intro z₀ hz₀
  refine EquicontinuousAt.equicontinuousWithinAt ?_ U
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have hr : 0 < R / 2 := half_pos hR
  have hsub : closedBall z₀ (R / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hR)).trans hRU
  obtain ⟨C, hC⟩ := hb _ hsub (isCompact_closedBall z₀ (R / 2))
  refine Metric.equicontinuousAt_of_continuity_modulus
    (fun z => 2 * C / (R / 2) * dist z z₀) ?_ F ?_
  · have hcont : Continuous fun z : ℂ => 2 * C / (R / 2) * dist z z₀ :=
      continuous_const.mul (continuous_id.dist continuous_const)
    simpa using hcont.tendsto z₀
  · filter_upwards [ball_mem_nhds z₀ hr] with z hz i
    rw [dist_comm]
    apply Complex.dist_le_div_mul_dist_of_mapsTo_ball
      ((hF i).mono (ball_subset_closedBall.trans hsub)) _ hz
    intro y hy
    rw [mem_closedBall]
    have hyC := hC i y (ball_subset_closedBall hy)
    have hzC := hC i z₀ (mem_closedBall_self hr.le)
    linarith [dist_le_norm_add_norm (F i y) (F i z₀)]

/-- Montel selection on a complex open set, with a proper target. -/
theorem montel [ProperSpace E] {U : Set ℂ} {F : ℕ → ℂ → E}
    (hU : IsOpen U) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hb : LocallyBounded F U) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → E), StrictMono φ ∧ DifferentiableOn ℂ g U ∧
      TendstoLocallyUniformlyOn (fun n => F (φ n)) g atTop U := by
  obtain ⟨φ, hφ, g, hg⟩ := ascoli (equicontinuousOn_of_locallyBounded hb hU hF) hU
    fun x hx => by
      obtain ⟨C, hC⟩ := hb {x} (singleton_subset_iff.2 hx) isCompact_singleton
      exact ⟨closedBall 0 C, isCompact_closedBall _ _, fun n =>
        mem_closedBall_zero_iff.2 (hC n x (mem_singleton x))⟩
  exact ⟨φ, g, hφ, hg.differentiableOn (Eventually.of_forall fun n => hF (φ n)) hU, hg⟩

#print axioms montel

end CatalanCore.Uniform.Decay.Machine.RH.LimitProof

