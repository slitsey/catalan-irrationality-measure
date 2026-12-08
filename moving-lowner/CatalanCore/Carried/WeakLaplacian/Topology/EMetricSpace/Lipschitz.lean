/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Metrizable.Basic

/-!
# Lipschitz maps from extended metric spaces

This file gives a real-valued Lipschitz estimate for the extended distance from a fixed point,
shows that the inclusion of a subset into a larger subset is `1`-Lipschitz, records that a map
Lipschitz on a set is locally Lipschitz on that set (`LipschitzOnWith.locallyLipschitzOn`), covers
any separable set on which a map is locally Lipschitz by countably many open sets on whose
intersections with the set the map is Lipschitz
(`LocallyLipschitzOn.exists_open_cover_lipschitzOnWith`), and shows (`LocallyLipschitzOn.comp`),
also for outer maps locally Lipschitz only on a set containing the image, that composing a function
locally Lipschitz on a set with a locally Lipschitz map keeps it locally Lipschitz on that set.

`LipschitzOnWith.closure_of_continuousWithinAt` extends a Lipschitz bound to the closure when
continuity is supplied only at the added points. `LipschitzOnWith.Icc_of_Ico` specializes this
to a half-open real interval. `LipschitzOnWith.edist_apply_min_le` controls a backward time clamp.

The declaration `TauCeti.lipschitzWith_toReal_edist` and its proof follow
[Mathlib pull request #41839](https://github.com/leanprover-community/mathlib4/pull/41839),
available under Apache 2.0.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti

end TauCeti

/-- Composing a function locally Lipschitz on `s` with a map locally Lipschitz on a set `t`
containing its image gives a function locally Lipschitz on `s`. -/
protected theorem LocallyLipschitzOn.comp {α β γ : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] [PseudoEMetricSpace γ] {g : β → γ} {f : α → β} {s : Set α}
    {t : Set β} (hg : LocallyLipschitzOn t g) (hf : LocallyLipschitzOn s f) (hst : MapsTo f s t) :
    LocallyLipschitzOn s (g ∘ f) := by
  intro x hx
  obtain ⟨Kf, u, hu, hKf⟩ := hf hx
  obtain ⟨Kg, v, hv, hKg⟩ := hg (hst hx)
  refine ⟨Kg * Kf, u ∩ f ⁻¹' v,
    inter_mem hu ((hf.continuousOn x hx).tendsto_nhdsWithin hst hv), ?_⟩
  exact hKg.comp (hKf.mono inter_subset_left) fun _ hy => hy.2
