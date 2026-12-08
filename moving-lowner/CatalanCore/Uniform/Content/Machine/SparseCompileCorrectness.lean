module

public import CatalanCore.Uniform.Content.Machine.SparseCompile
public import CatalanCore.Uniform.Content.Machine.SparseCompilerCoreCorrectness
public import CatalanCore.Uniform.Content.Machine.SparseChartCorrectness
public import CatalanCore.Uniform.Content.Machine.HeadCompileCorrectness
public import CatalanCore.Uniform.Content.Machine.Integrate
import all CatalanCore.Uniform.Content.Machine.SparseCompile
import all CatalanCore.Uniform.Content.Machine.SparseScalarControl
import all CatalanCore.Uniform.Content.Machine.SparsePivotDispatch
import all CatalanCore.Uniform.Content.Machine.SparseCompilerCore
import all CatalanCore.Uniform.Content.Machine.SparseCompilerCoreCorrectness
import all CatalanCore.Uniform.Content.Machine.SparseChartCorrectness
import all CatalanCore.Uniform.Content.Machine.Integrate

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity MeasureTheory Set Filter
namespace GExpr.SparseCompile

private theorem pivotRuns_correct (E : GExpr) (skip : Bool) (env : List ℤ)
    (lo hi : ℚ) (hlo : 0<lo) :
    GExpr.ChartCompile.Correct E env lo hi (pivotRuns skip env lo hi E) := by
  cases hp : GExpr.PivotDispatch.compile? GExpr.ScalarControl.compileAt skip env lo hi E with
  | none =>
    simpa only [pivotRuns,hp] using GExpr.ScalarControl.compileAt_correct E skip env lo hi hlo
  | some rs =>
    simpa only [pivotRuns,hp] using
      GExpr.PivotDispatch.compile?_correct GExpr.ScalarControl.compileAt
        GExpr.ScalarControl.compileAt_correct E skip env lo hi hlo hp

private theorem headDispatch_density_eq_ae (E : GExpr) (X U : ℚ) :
    guardedAffineDensity .direct (guardedAffineEmit (1/U) X (headDispatch E X U))
      =ᵐ[volume] guardedAffineDensity .direct (guardedAffineEmit (1/U) X (E.compileHead X U)) := by
  by_cases hw : 0<U ∧ 1/U<X
  · have hp := one_div_pos.mpr hw.1
    have hc := GExpr.ChartCompile.emission_correct E [] (1/U) X _
      (pivotRuns_correct E true [] (1/U) X hp)
    have hr := HeadCompile.compileAt_emission_ae E [] (1/U) X hp
    have hc' : (fun x => E.contAt [] x)=ᵐ[volume.restrict (Ioo ((1/U:ℚ):ℝ) (X:ℝ))]
        guardedAffineDensity .direct (guardedAffineEmit (1/U) X (headDispatch E X U)) := by
      simpa only [headDispatch,if_pos hw] using hc
    have hr' : (fun x => E.contAt [] x)=ᵐ[volume.restrict (Ioo ((1/U:ℚ):ℝ) (X:ℝ))]
        guardedAffineDensity .direct (guardedAffineEmit (1/U) X (E.compileHead X U)) := by
      simpa only [GExpr.compileHead,HeadCompile.Kernel.runs_eq,HeadCompile.runs,if_pos hw] using hr
    have hlocal := hc'.symm.trans hr'
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hlocal] with x hx
    by_cases hm : x∈Ioo ((1/U:ℚ):ℝ) (X:ℝ)
    · exact hx hm
    · rw [headDensity_zero_outside (1/U) X (headDispatch E X U) hm,
        headDensity_zero_outside (1/U) X (E.compileHead X U) hm]
  · simp only [headDispatch,if_neg hw,GExpr.compileHead,HeadCompile.Kernel.runs_eq,
      HeadCompile.runs,if_neg hw,List.map_nil]
    exact Filter.EventuallyEq.rfl

private theorem headDispatch_value_eq (E : GExpr) (X U : ℚ) :
    guardedAffineValue .direct (guardedAffineEmit (1/U) X (headDispatch E X U)) =
      guardedAffineValue .direct (guardedAffineEmit (1/U) X (E.compileHead X U)) := by
  have he := integral_congr_ae (headDispatch_density_eq_ae E X U)
  rw [guardedAffine_guards_eval .direct (1/U) X (headDispatch E X U) (by intro h; cases h),
    guardedAffine_guards_eval .direct (1/U) X (E.compileHead X U) (by intro h; cases h)] at he
  exact_mod_cast he

private theorem head_density_eq_ae (E : GExpr) (X U : ℚ) :
    guardedAffineDensity .direct (guardedAffineEmit (1/U) X (E.compileHeadSparse X U))
      =ᵐ[volume] guardedAffineDensity .direct (guardedAffineEmit (1/U) X (E.compileHead X U)) := by
  cases hp : readPacket? E with
  | none =>
    simpa only [GExpr.compileHeadSparse,hp] using headDispatch_density_eq_ae E X U
  | some packet =>
    by_cases hw : 0<U ∧ 1/U<X
    · have hs := packet_emission_ae packet (1/U) X
      have hf : (fun x => itemsValue packet.items x)=E.cont :=
        funext (readPacket_value E packet hp)
      rw [hf] at hs
      have hr : E.cont =ᵐ[volume.restrict (Ioo ((1/U:ℚ):ℝ) (X:ℝ))]
          guardedAffineDensity .direct (guardedAffineEmit (1/U) X (E.compileHead X U)) := by
        have hcont : E.cont = fun x : ℝ => E.contAt [] x := by
          funext x; simp only [GExpr.cont]
        rw [hcont]
        simpa only [GExpr.compileHead,GExpr.HeadCompile.Kernel.runs_eq,
          GExpr.HeadCompile.runs,if_pos hw,GExpr.cont] using
          GExpr.HeadCompile.compileAt_emission_ae E [] (1/U) X (one_div_pos.mpr hw.1)
      have hs' : E.cont =ᵐ[volume.restrict (Ioo ((1/U:ℚ):ℝ) (X:ℝ))]
          guardedAffineDensity .direct (guardedAffineEmit (1/U) X (E.compileHeadSparse X U)) := by
        simpa only [GExpr.compileHeadSparse,hp,Packet.head,if_pos hw] using hs
      have hlocal := hs'.symm.trans hr
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hlocal] with x hx
      by_cases hm : x ∈ Ioo ((1/U:ℚ):ℝ) (X:ℝ)
      · exact hx hm
      · rw [headDensity_zero_outside (1/U) X (E.compileHeadSparse X U) hm,
          headDensity_zero_outside (1/U) X (E.compileHead X U) hm]
    · simp only [GExpr.compileHeadSparse,hp,Packet.head,if_neg hw,GExpr.compileHead,
        GExpr.HeadCompile.Kernel.runs,if_neg hw,List.map_nil]
      exact Filter.EventuallyEq.rfl

end GExpr.SparseCompile

theorem GExpr.compileHeadSparse_ae (E : GExpr) {X : ℚ} (h : E.WFCore X) {U : ℚ}
    (hU : 0<U) (hUX : 1/X≤U) :
    E.cont =ᵐ[volume.restrict (Ioo (U:ℝ)⁻¹ (X:ℝ))]
      guardedAffineDensity .direct (guardedAffineEmit (1/U) X (E.compileHeadSparse X U)) := by
  exact (E.compileHead_ae h hU hUX).trans
    ((GExpr.SparseCompile.head_density_eq_ae E X U).symm.filter_mono
      MeasureTheory.ae_restrict_le)

theorem GExpr.compileHeadSparse_value_eq (E : GExpr) (X U : ℚ) :
    guardedAffineValue .direct (guardedAffineEmit (1/U) X (E.compileHeadSparse X U)) =
      guardedAffineValue .direct (guardedAffineEmit (1/U) X (E.compileHead X U)) := by
  have he := integral_congr_ae (GExpr.SparseCompile.head_density_eq_ae E X U)
  rw [guardedAffine_guards_eval .direct (1/U) X (E.compileHeadSparse X U) (by intro h; cases h),
    guardedAffine_guards_eval .direct (1/U) X (E.compileHead X U) (by intro h; cases h)] at he
  exact_mod_cast he

#print axioms GExpr.compileHeadSparse_ae
#print axioms GExpr.compileHeadSparse_value_eq
end CatalanCore.Uniform.Content.Generic.UR
