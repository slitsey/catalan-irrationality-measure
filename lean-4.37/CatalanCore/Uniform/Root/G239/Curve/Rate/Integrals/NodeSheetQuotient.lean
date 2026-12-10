module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.NodePath
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set

noncomputable def nodeSheetQuotient (f : ℂ → ℂ) (a b : ℝ) (w : ℂ) : ℝ → ℂ :=
  dslope (fun s => f (nodePath a b w s)) (1/2)

theorem nodeSheetQuotient_reconstruct (f : ℂ → ℂ) (a b : ℝ) (w : ℂ) (s : ℝ) :
    f (nodePath a b w s)=f w+((s-1/2 : ℝ) : ℂ)*nodeSheetQuotient f a b w s := by
  have h := sub_smul_dslope (fun s => f (nodePath a b w s)) (1/2) s
  rw [nodePath_half] at h
  simpa only [nodeSheetQuotient,Complex.real_smul,add_comm] using (eq_add_of_sub_eq h.symm)

theorem nodeSheetQuotient_continuous (f : ℂ → ℂ) (a b : ℝ) (w : ℂ)
    (hc : ContinuousOn (fun s => f (nodePath a b w s)) (Icc (0 : ℝ) 1))
    (hd : DifferentiableAt ℝ (fun s => f (nodePath a b w s)) (1/2)) :
    ContinuousOn (nodeSheetQuotient f a b w) (Icc (0 : ℝ) 1) := by
  exact (continuousOn_dslope (Icc_mem_nhds (by norm_num : (0 : ℝ)<1/2)
    (by norm_num : (1/2 : ℝ)<1))).mpr ⟨hc,hd⟩

theorem nodeSheetQuotient_half (f : ℂ → ℂ) (a b : ℝ) (w : ℂ) (u : ℂ)
    (hd : HasDerivAt (fun s => f (nodePath a b w s)) u (1/2)) :
    nodeSheetQuotient f a b w (1/2)=u := by
  rw [nodeSheetQuotient,dslope_same]
  exact hd.deriv

#print axioms nodeSheetQuotient_reconstruct
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
