module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Escape
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Tails
public import Mathlib.Topology.Order.WithTop

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc

open Set Filter Topology

/-- A positive finite duration, or an infinite duration. -/
inductive Duration where
  | finite (bound : ℝ) (positive : 0 < bound)
  | infinite

def Duration.interval : Duration → Set ℝ
  | .finite B _ => Ioo 0 B
  | .infinite => Ioi 0

def Duration.terminalFilter : Duration → Filter ℝ
  | .finite B _ => 𝓝[<] B
  | .infinite => atTop

def Duration.height : Duration → WithTop ℝ
  | .finite B _ => B
  | .infinite => ⊤

theorem Duration.height_injective : Function.Injective Duration.height := by
  intro d e h
  cases d with
  | finite B hB =>
    cases e with
    | finite C hC =>
      have : B = C := WithTop.coe_injective h
      subst C
      rfl
    | infinite => exact (WithTop.coe_ne_top h).elim
  | infinite =>
    cases e with
    | finite C hC => exact (WithTop.top_ne_coe h).elim
    | infinite => rfl

instance Duration.terminalFilter_neBot (d : Duration) : NeBot d.terminalFilter := by
  cases d <;> dsimp [Duration.terminalFilter] <;> infer_instance

theorem Duration.eventually_interval (d : Duration) :
    ∀ᶠ t in d.terminalFilter, t ∈ d.interval := by
  cases d with
  | finite B hB =>
    rw [Duration.terminalFilter, Duration.interval, ← nhdsWithin_Ioo_eq_nhdsLT hB]
    exact self_mem_nhdsWithin
  | infinite => exact eventually_gt_atTop 0

theorem Duration.tendsto_height (d : Duration) :
    Tendsto ((↑) : ℝ → WithTop ℝ) d.terminalFilter (𝓝 d.height) := by
  cases d with
  | finite B hB => exact WithTop.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  | infinite => exact WithTop.tendsto_coe_atTop

theorem Duration.connected_tails {X : Type*} [TopologicalSpace X] (d : Duration)
    (f : ℝ → X) (hf : ContinuousOn f d.interval) :
    ∀ s ∈ Filter.map f d.terminalFilter,
      ∃ t ∈ Filter.map f d.terminalFilter, t ⊆ s ∧ IsPreconnected t := by
  cases d with
  | finite B hB => exact connected_tails_finite f hB hf
  | infinite => exact connected_tails_infinite f hf

noncomputable def duration {W : ℂ → ℂ} (s : Seed W) : Duration := by
  classical
  exact if hb : BddAbove (reach s) then .finite (sSup (reach s)) (reach_sup_pos s hb)
    else .infinite

theorem duration_interval {W : ℂ → ℂ} (s : Seed W) : (duration s).interval = reach s := by
  classical
  unfold duration
  split_ifs with hb
  · exact (reach_eq_Ioo s hb).symm
  · exact (reach_eq_Ioi s hb).symm

theorem maximalLift_escapes {W : ℂ → ℂ}
    (hhol : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) (s : Seed W) :
    Tendsto (liftHalfPlane s) (duration s).terminalFilter (cocompact HalfPlane) := by
  classical
  unfold duration
  split_ifs with hb
  · change Tendsto _ (𝓝[<] (sSup (reach s))) _
    have heq : 𝓝[reach s] (sSup (reach s)) = 𝓝[<] (sSup (reach s)) := by
      exact (congrArg (nhdsWithin (sSup (reach s))) (reach_eq_Ioo s hb)).trans
        (nhdsWithin_Ioo_eq_nhdsLT (reach_sup_pos s hb))
    rw [← heq]
    exact maximalLift_escapes_finite hhol hreg s hb
  · exact maximalLift_escapes_infinite hhol hreg s hb

#print axioms maximalLift_escapes

end CatalanCore.Uniform.Decay.Machine.Lowner.Arc

