/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CatalanCore.Carried.Chebotarev.Topology.Algebra.Order.Field

set_option autoImplicit true


public section

namespace Real

open Filter Topology

/-- `log (1 / (s - a))` tends to `+∞` as `s` decreases to `a`. At `a = 1` this is the divergence
driving the Dirichlet density asymptotics. -/
theorem tendsto_log_one_div_sub_atTop (a : ℝ) :
    Tendsto (fun s : ℝ ↦ log (1 / (s - a))) (𝓝[>] a) atTop := by
  simpa only [one_div, pow_one, Function.comp_def] using
    tendsto_log_atTop.comp (TauCeti.tendsto_inv_pow_sub_nhdsGT (a := a) one_ne_zero)

end Real
