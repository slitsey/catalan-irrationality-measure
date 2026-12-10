module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.EndOrders
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.EndDisc

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric Matrix Bornology Asymptotics CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

set_option maxHeartbeats 800000 in
theorem EndDisc.model_type {P : Parameters} {C : Curve P} {k : Fin 6} {E : EndpointPhases C k}
    (D : EndDisc E) {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) (o : Offset P) (parity : Fin 2)
    (r : Fin 4) : ModelRowOn C.toEnds ((offset P o).n : ℤ)
      (ball (endpointCentre C k : ℂ) D.radius) (weights P o parity κ t)
      (fun a z => physicalModel P k E.f κ t o parity z r a) := by
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  constructor
  · intro a z hz
    have ha : AnalyticAt ℂ (physicalModel P k E.f κ t o parity) z :=
      (D.model_holo κ ht o parity).analyticAt ((isOpen_ball.inter nonreal_open).mem_nhds hz)
    exact (frame_entry_analytic ha r a).differentiableAt.differentiableWithinAt
  · intro I x hxI hx a
    exact D.model_jumps hκ ht o parity I hxI hx r a
  · intro p hp hpU a
    have hmark := endOrder_marked C hp
    have hne := (D.phases (p.1 : ℂ) hpU).marked_ne
    have hpcC : (p.1 : ℂ) = (endpointCentre C k : ℂ) := by
      by_contra he
      exact hne ⟨hmark,by simpa only [Set.mem_singleton_iff] using he⟩
    have hpc : p.1 = endpointCentre C k := Complex.ofReal_injective hpcC
    have hexp := endOrder_at_simple C k hp hpc a
    by_cases hactive : a = activeSecond k ∨ a = activeFirst k
    · have hs := D.scalars (endpointCentre C k : ℂ) (mem_ball_self D.radius_pos)
      have hw := hs.actual_weight o parity ht0
      have h₀ := hs.offset_weight o 0
      have h₁ := hs.offset_weight o 1
      have ho : (fun z => physicalModel P k E.f κ t o parity z r a) =O[𝓝 (endpointCentre C k : ℂ)]
          (fun z => ‖z-endpointCentre C k‖ ^ (-1/4 : ℝ)) :=
        modelAt_active_order k κ E.f_germ E.f_centre E.f_derivative hw.1 h₀.1 h₁.1 r a hactive
      obtain ⟨B,hB⟩ := ho.bound
      refine ⟨B,?_⟩
      rw [hpc]
      filter_upwards [hB] with z hz
      intro _
      have hn : 0 ≤ ‖z-endpointCentre C k‖ ^ (-1/4 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
      simpa only [hexp,if_pos hactive,Real.norm_of_nonneg hn] using hz
    · have hpass : ∃ b : Fin 2, sheetPlacement k a = Sum.inr b := by
        cases he : sheetPlacement k a with
        | inl b => exact False.elim (hactive ((placement_active_iff k a).mp ⟨b,he⟩))
        | inr b => exact ⟨b,rfl⟩
      obtain ⟨b,hb⟩ := hpass
      refine ⟨max ‖spectatorUpper κ k‖ ‖spectatorLower κ k‖,Eventually.of_forall (fun z _ => ?_)⟩
      rw [hexp,if_neg hactive,Real.rpow_zero,mul_one]
      exact modelAt_passive_bound k κ E.f (fun z => physicalBandWeight P o parity t z k)
        (endpointD k P o 0) (endpointD k P o 1) z r a b hb
  · intro hz
    exact False.elim ((D.phases 0 hz).singular_ne.2.1 rfl)
  · intro hU
    have hbound : IsBounded (ball (endpointCentre C k : ℂ) D.radius) := isBounded_ball
    have hcompl := isBounded_def.mp hbound
    have he : (∅ : Set ℂ) ∈ cobounded ℂ := by
      simpa only [inter_compl_self] using inter_mem hU hcompl
    exact False.elim (Filter.empty_notMem (cobounded ℂ) he)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

