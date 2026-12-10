module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.ClockLift
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.ComplexDefs
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology
namespace FiniteEnd.AnalyticLift
variable {W : ℂ → ℂ} {c : ℂ} {X : Type*} [TopologicalSpace X]
  {E : Ends W X} {e : Fin 3} {A : LevelArc c E e} {F : FiniteEnd A} (L : F.AnalyticLift)

 theorem endpoint_derivative : deriv L.map 1 = ((deriv F.extension F.point)⁻¹*I)*(3*(F.bound:ℂ)) := by
  obtain ⟨g,hga,hgv,hgd,heq⟩ := F.end_time_chart
  let q : ℂ → ℂ := fun z => g (F.timeC z)
  have hqa : AnalyticAt ℂ q 1 := by
    simpa only [Function.comp_def] using AnalyticAt.comp (f := F.timeC)
      (show AnalyticAt ℂ g (F.timeC 1) by simpa [FiniteEnd.timeC] using hga)
      (show AnalyticAt ℂ F.timeC 1 by unfold FiniteEnd.timeC; fun_prop)
  have htime : HasDerivAt F.timeC (3*(F.bound:ℂ)) 1 := by
    change HasDerivAt (fun z : ℂ => (F.bound:ℂ)*z^3) (3*(F.bound:ℂ)) 1
    convert ((hasDerivAt_id (1:ℂ)).pow 3).const_mul (F.bound:ℂ) using 1 <;> simp [id_eq] <;> ring
  have hqd : HasDerivAt q (((deriv F.extension F.point)⁻¹*I)*(3*(F.bound:ℂ))) 1 := by
    have hg' : HasDerivAt g ((deriv F.extension F.point)⁻¹*I) (F.timeC 1) := by
      simpa [FiniteEnd.timeC] using hgd
    simpa only [Function.comp_def] using hg'.comp 1 htime
  have hreal : ∀ᶠ σ : ℝ in 𝓝[<] 1, L.map (σ:ℂ)=q (σ:ℂ) := by
    have hp : ∀ᶠ σ : ℝ in 𝓝[<] 1, 0<σ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [F.time_end.eventually heq,self_mem_nhdsWithin,hp] with σ hσ h1 h0
    rw [L.interior_eq ⟨h0,h1⟩]
    dsimp only [FiniteEnd.inner,q]
    rw [F.timeC_real]
    exact hσ
  have hcomplex := analytic_eq_of_real_left
    (L.analytic 1 (L.contains 1 (by norm_num))) hqa hreal
  simp only [Complex.ofReal_one] at hcomplex
  rw [hcomplex.deriv_eq,hqd.deriv]

 theorem project_endpoint_derivative (ξ η : ℝ) (hpoint : F.point ≠ 0) :
    deriv (fun z => CoverAux.projection ξ η (L.map z)) 1 =
      (CoverAux.zPrime η F.point*((deriv F.extension F.point)⁻¹*I))*(3*(F.bound:ℂ)) := by
  have hproj : HasDerivAt (CoverAux.projection ξ η) (CoverAux.zPrime η F.point) (L.map 1) := by
    rw [L.endpoint]
    exact Primitive.projection_hasDerivAt ξ η hpoint
  have hv := (L.analytic 1 (L.contains 1 (by norm_num))).differentiableAt.hasDerivAt
  have hd := hproj.comp 1 hv
  rw [L.endpoint_derivative] at hd
  simpa only [Function.comp_def,mul_assoc] using hd.deriv

 theorem project_endpoint_im_neg (ξ η : ℝ) (hpoint : F.point ≠ 0)
    (htan : (CoverAux.zPrime η F.point*((deriv F.extension F.point)⁻¹*I)).im<0) :
    (deriv (fun z => CoverAux.projection ξ η (L.map z)) 1).im<0 := by
  rw [L.project_endpoint_derivative ξ η hpoint]
  rw [show 3*(F.bound:ℂ)=((3*F.bound:ℝ):ℂ) from by push_cast; rfl,Complex.mul_im]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
  exact mul_neg_of_neg_of_pos htan (mul_pos (by norm_num) F.positive)
end FiniteEnd.AnalyticLift
#print axioms FiniteEnd.AnalyticLift.endpoint_derivative
#print axioms FiniteEnd.AnalyticLift.project_endpoint_im_neg
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc

