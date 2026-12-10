module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.EndpointConstants
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Factors

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set CatalanMeasure.Parametric

theorem boundary_value_of_constant {S : Set ℝ} {e : ℝ} {f : ℝ → ℂ} {c : ℂ}
    (he : e ∈ closure S) (hf : ContinuousWithinAt f S e) (hc : ∀ x ∈ S, f x = c) : f e = c := by
  haveI : NeBot (𝓝[S] e) := mem_closure_iff_nhdsWithin_neBot.mp he
  have heq : f =ᶠ[𝓝[S] e] (fun _ => c) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hc x hx
  exact tendsto_nhds_unique hf.tendsto (tendsto_const_nhds.congr' heq.symm)

theorem curve_real_g_continuous {P : Parameters} (C : Curve P) (a : Fin 4) :
    Continuous (fun x : ℝ => C.g a x) := by
  apply continuousOn_univ.mp
  exact (C.g_cont a).comp Complex.continuous_ofReal.continuousOn (fun _ _ => by simp)

theorem endpoint_band_closure {P : Parameters} (C : Curve P) (k : Fin 6) :
    endpointCentre C k ∈ closure (C.interval (bandInterval k)) := by
  rw [Seams.interval_closure]
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := C.order
  fin_cases k <;> norm_num [endpointCentre,bandInterval] <;> linarith

theorem rowProduct_analytic_ne {p : Beta.Tuple} {z : ℂ}
    (hs : AnalyticAt ℂ Beta.sq z) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    AnalyticAt ℂ (Seams.rowProduct p) z ∧ Seams.rowProduct p z ≠ 0 := by
  have hZ : AnalyticAt ℂ Beta.z₂ z := by
    change AnalyticAt ℂ (fun w : ℂ => w+Beta.sq w) z
    simpa only [Pi.add_def,id_eq] using analyticAt_id.add hs
  have hr : AnalyticAt ℂ (fun w : ℂ => 1-1/w) z :=
    analyticAt_const.sub (analyticAt_const.div analyticAt_id h0)
  have hr0 := Weights.one_sub_inv_ne_zero h0 h1
  constructor
  · exact ((hZ.zpow (Beta.z₂_ne_zero z)).mul (hr.zpow hr0)).mul (analyticAt_id.zpow h0)
  · exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (Beta.z₂_ne_zero z)) (zpow_ne_zero _ hr0)) (zpow_ne_zero _ h0)

theorem columnProduct_analytic_ne {p : Beta.Tuple} {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    AnalyticAt ℂ (Seams.columnProduct p) z ∧ Seams.columnProduct p z ≠ 0 := by
  have h1z := sub_ne_zero.mpr (Ne.symm h1)
  constructor
  · exact (analyticAt_id.zpow h0).mul ((analyticAt_const.sub analyticAt_id).zpow h1z)
  · exact mul_ne_zero (zpow_ne_zero _ h0) (zpow_ne_zero _ h1z)

def nominalScalar (P : Parameters) (k : Fin 6) (j : ℕ) (z : ℂ) : ℂ :=
  if k = 0 ∨ k = 4 ∨ k = 5 then Seams.rowProduct (Beta.nominal P j) z
  else if k = 1 then (z+Beta.sqUpper z)^(-2*(Beta.nominal P j).g)
  else Seams.columnProduct (Beta.nominal P j) z

theorem nominalScalar_ne_zero (P : Parameters) (k : Fin 6) (j : ℕ) {z : ℂ}
    (h0 : z ≠ 0) (h1 : z ≠ 1) : nominalScalar P k j z ≠ 0 := by
  unfold nominalScalar
  split_ifs
  · exact mul_ne_zero
      (mul_ne_zero (zpow_ne_zero _ (Beta.z₂_ne_zero z))
        (zpow_ne_zero _ (Weights.one_sub_inv_ne_zero h0 h1))) (zpow_ne_zero _ h0)
  · exact zpow_ne_zero _ (Beta.add_sqUpper_ne_zero z)
  · exact mul_ne_zero (zpow_ne_zero _ h0) (zpow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h1)))

theorem nominalScalar_germ {P : Parameters} (C : Curve P) (k : Fin 6) (j : ℕ) :
    AnalyticAt ℂ (nominalScalar P k j) (endpointCentre C k : ℂ) ∧
      nominalScalar P k j (endpointCentre C k) ≠ 0 := by
  change AnalyticAt ℂ (fun z => nominalScalar P k j z) (endpointCentre C k : ℂ) ∧
    nominalScalar P k j (endpointCentre C k) ≠ 0
  obtain ⟨hm,h0,h1⟩ := endpointCentre_regular C k
  have h0C : (endpointCentre C k : ℂ) ≠ 0 := by exact_mod_cast h0
  have h1C : (endpointCentre C k : ℂ) ≠ 1 := by exact_mod_cast h1
  by_cases hk : k = 0 ∨ k = 4 ∨ k = 5
  · have hext : endpointCentre C k < -1 ∨ 1 < endpointCentre C k := by
      rcases hk with rfl|rfl|rfl
      · exact Or.inl C.order.1
      · exact Or.inr C.order.2.2.2.2.2.2.1
      · exact Or.inr (C.order.2.2.2.2.2.2.1.trans C.order.2.2.2.2.2.2.2)
    simpa only [nominalScalar,hk,ite_true] using
      (rowProduct_analytic_ne (p := Beta.nominal P j) (Weights.sq_analyticAt_real _ hext) h0C h1C)
  by_cases hc : k = 1
  · subst k
    change AnalyticAt ℂ (fun z : ℂ => (z+Beta.sqUpper z)^(-2*(Beta.nominal P j).g)) (C.cb : ℂ) ∧
      ((C.cb : ℂ)+Beta.sqUpper C.cb)^(-2*(Beta.nominal P j).g) ≠ 0
    have hZ : AnalyticAt ℂ (fun z : ℂ => z+Beta.sqUpper z) (C.cb : ℂ) :=
      analyticAt_id.add (Beta.analyticAt_sqUpper_real hm h1)
    constructor
    · exact hZ.fun_zpow (Beta.add_sqUpper_ne_zero (C.cb : ℂ)) (n := -2*(Beta.nominal P j).g)
    · exact zpow_ne_zero (-2*(Beta.nominal P j).g) (Beta.add_sqUpper_ne_zero (C.cb : ℂ))
  · simpa only [nominalScalar,hk,hc,ite_false] using (columnProduct_analytic_ne (p := Beta.nominal P j) h0C h1C)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
