module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterLog

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

noncomputable def quarterRoot (r J : ℝ) (u : ℂ) : ℂ :=
  if r = J then u else realRadicalExtension r J ((J : ℂ)+u^2)

noncomputable def quarterRoots (rs : List ℝ) (J : ℝ) (u : ℂ) : ℂ :=
  (rs.map fun r => quarterRoot r J u).prod

theorem quarterRoot_analytic (r J : ℝ) : AnalyticAt ℂ (quarterRoot r J) 0 := by
  by_cases hr : r = J
  · have heq : quarterRoot r J = id := by funext u; simp only [quarterRoot,if_pos hr,id_eq]
    rw [heq]
    exact analyticAt_id
  · have heq : quarterRoot r J = (fun u : ℂ => realRadicalExtension r J ((J : ℂ)+u^2)) := by
      funext u
      exact if_neg hr
    rw [heq]
    have ha : AnalyticAt ℂ (realRadicalExtension r J) ((J : ℂ)+(0 : ℂ)^2) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] using
        realRadicalExtension_analyticAt r J (Ne.symm hr)
    have hu : AnalyticAt ℂ (fun u : ℂ => (J : ℂ)+u^2) 0 := analyticAt_const.add (analyticAt_id.pow 2)
    exact AnalyticAt.comp (f := fun u : ℂ => (J : ℂ)+u^2) ha hu

theorem quarterRoots_analytic (rs : List ℝ) (J : ℝ) : AnalyticAt ℂ (quarterRoots rs J) 0 := by
  induction rs with
  | nil => exact analyticAt_const
  | cons r rs ih => exact (quarterRoot_analytic r J).mul ih

theorem quarterRoot_nonzero_at_zero {r J : ℝ} (hr : r ≠ J) : quarterRoot r J 0 ≠ 0 := by
  simp only [quarterRoot,if_neg hr,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero]
  exact realRadicalExtension_ne_zero r J (by exact_mod_cast Ne.symm hr)

theorem quarterRoot_eq_radical (r J : ℝ) {u : ℂ} (hu : u ∈ quarter) :
    quarterRoot r J u = realRadicalExtension r J ((J : ℂ)+u^2) := by
  by_cases hr : r = J
  · subst r
    simp only [quarterRoot,if_pos rfl,realRadicalExtension,lt_self_iff_false,if_false,add_sub_cancel_left]
    exact (quarter_sqrt_square hu).symm
  · exact if_neg hr

theorem quarterRoots_eq_extension (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0)
    {u : ℂ} (hu : u ∈ quarter) :
    quarterRoots d.roots (d.realProjection j) u =
      d.rootsExtension (d.realProjection j) (d.z (quarterLift d j u)) := by
  rw [quarterLift_projection d h hj,Data.z_ofReal]
  unfold quarterRoots Data.rootsExtension
  congr 1
  apply List.map_congr_left
  intro r hr
  exact quarterRoot_eq_radical r _ hu

noncomputable def quarterPi (d : Data) (j : ℝ) (u : ℂ) : ℂ :=
  d.piExtension (d.realProjection j) ((d.realProjection j : ℂ)+u^2)

noncomputable def quarterY (d : Data) (j : ℝ) (u : ℂ) : ℂ :=
  (Real.sqrt d.A : ℂ)*CoverAux.eval d.H ((d.realProjection j : ℂ)+u^2)*
    tipRoot d.η (quarterLift d j u)*quarterRoots d.roots (d.realProjection j) u

noncomputable def quarterExp (d : Data) (j : ℝ) (u : ℂ) : ℂ :=
  (CoverAux.eval d.N ((d.realProjection j : ℂ)+u^2)+quarterY d j u)/quarterPi d j u

theorem quarterPi_analytic (d : Data) (j : ℝ) (h1 : d.realProjection j ≠ 1)
    (he : d.realProjection j ≠ d.e) : AnalyticAt ℂ (quarterPi d j) 0 := by
  have ha : AnalyticAt ℂ (d.piExtension (d.realProjection j))
      ((d.realProjection j : ℂ)+(0 : ℂ)^2) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] using
      d.piExtension_analyticAt (d.realProjection j) h1 he
  have hu : AnalyticAt ℂ (fun u : ℂ => (d.realProjection j : ℂ)+u^2) 0 :=
    analyticAt_const.add (analyticAt_id.pow 2)
  exact AnalyticAt.comp (f := fun u : ℂ => (d.realProjection j : ℂ)+u^2) ha hu

theorem quarterY_analytic (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0) :
    AnalyticAt ℂ (quarterY d j) 0 := by
  have hz : AnalyticAt ℂ (fun u : ℂ => (d.realProjection j : ℂ)+u^2) 0 :=
    analyticAt_const.add (analyticAt_id.pow 2)
  have hH : AnalyticAt ℂ (fun z => CoverAux.eval d.H z) ((d.realProjection j : ℂ)+(0 : ℂ)^2) :=
    (Polynomial.differentiable (d.H.map (algebraMap ℝ ℂ))).analyticAt _
  have ht : AnalyticAt ℂ (fun u => tipRoot d.η (quarterLift d j u)) 0 := by
    have ha : AnalyticAt ℂ (tipRoot d.η) (quarterLift d j 0) := by
      simpa only [quarterLift_zero d h j] using tipRoot_analytic_real d.η hj
    exact ha.comp (quarterLift_analytic d h j)
  have hHc := AnalyticAt.comp (f := fun u : ℂ => (d.realProjection j : ℂ)+u^2) hH hz
  exact ((analyticAt_const.mul hHc).mul ht).mul (quarterRoots_analytic d.roots _)

theorem quarterY_eq_extension (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0)
    {u : ℂ} (hu : u ∈ quarter) :
    quarterY d j u = d.yExtension (d.realProjection j) (quarterLift d j u) := by
  rw [quarterY,Data.yExtension,quarterLift_projection d h hj,Data.z_ofReal,
    quarterRoots_eq_extension d h hj hu]
  rw [quarterLift_projection d h hj,Data.z_ofReal]

theorem quarterExp_analytic (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0)
    (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e) :
    AnalyticAt ℂ (quarterExp d j) 0 := by
  have hz : AnalyticAt ℂ (fun u : ℂ => (d.realProjection j : ℂ)+u^2) 0 :=
    analyticAt_const.add (analyticAt_id.pow 2)
  have hN : AnalyticAt ℂ (fun z => CoverAux.eval d.N z) ((d.realProjection j : ℂ)+(0 : ℂ)^2) :=
    (Polynomial.differentiable (d.N.map (algebraMap ℝ ℂ))).analyticAt _
  have hNc := AnalyticAt.comp (f := fun u : ℂ => (d.realProjection j : ℂ)+u^2) hN hz
  apply (hNc.add (quarterY_analytic d h hj)).div (quarterPi_analytic d j h1 he)
  simpa only [quarterPi,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] using
    d.piExtension_ne_zero (d.realProjection j) hp h1 he

theorem quarterExp_eq_cover (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0)
    {u : ℂ} (hu : u ∈ quarter) : quarterExp d j u = d.phaseExp (quarterLift d j u) := by
  rw [← d.phaseExpExtension_eq h.η_pos (d.realProjection j) (quarterLift_mem_upper d h hj hu)]
  change (CoverAux.eval d.N ((d.realProjection j : ℂ)+u^2)+quarterY d j u)/quarterPi d j u = _
  rw [Data.phaseExpExtension,quarterLift_projection d h hj,Data.z_ofReal,← quarterY_eq_extension d h hj hu]
  rfl

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
