/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Adapted from TauCeti/Analysis/Analytic/Inverse.lean, the local inverse and implicit root
proofs. This module imports Mathlib and the curve definitions, not Tau Ceti.
-/
module

public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Set Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem analyticAt_localInverse {f : E → F} {L : E ≃L[𝕜] F} {a : E}
    (hf : HasStrictFDerivAt f (L : E →L[𝕜] F) a) (ha : AnalyticAt 𝕜 f a) :
    AnalyticAt 𝕜 (hf.localInverse f L a) (f a) := by
  rw [HasStrictFDerivAt.localInverse_def]
  set Θ := hf.toOpenPartialHomeomorph f
  have hΘ : ⇑Θ = f := hf.toOpenPartialHomeomorph_coe
  have hL : fderiv 𝕜 Θ a = L := hΘ ▸ hf.hasFDerivAt.fderiv
  rw [← hΘ] at ha ⊢
  exact Θ.analyticAt_symm' hf.mem_toOpenPartialHomeomorph_source ha hL

theorem analyticAt_implicitFunction [CompleteSpace F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
    {φ : ImplicitFunctionData 𝕜 E F G}
    (hl : AnalyticAt 𝕜 φ.leftFun φ.pt) (hr : AnalyticAt 𝕜 φ.rightFun φ.pt) :
    AnalyticAt 𝕜 φ.implicitFunction.uncurry (φ.prodFun φ.pt) := by
  rw [ImplicitFunctionData.implicitFunction_def, Function.uncurry_curry, ← HasStrictFDerivAt.localInverse_def]
  exact analyticAt_localInverse φ.hasStrictFDerivAt
    ((hl.prod hr).congr (.of_forall fun x => (φ.prodFun_apply x).symm))

theorem analyticAt_implicitFunctionOfProdDomain [CompleteSpace F]
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
    {f : E₁ × E → F} {f'u : E₁ × E →L[𝕜] F} {u : E₁ × E}
    (dfu : HasStrictFDerivAt f f'u u) (if₂u : (f'u ∘L .inr 𝕜 E₁ E).IsInvertible)
    (hf : AnalyticAt 𝕜 f u) :
    AnalyticAt 𝕜 (dfu.implicitFunctionOfProdDomain if₂u) u.1 := by
  rw [HasStrictFDerivAt.implicitFunctionOfProdDomain_def]
  set φ := dfu.implicitFunctionDataOfProdDomain if₂u
  have hφ : AnalyticAt 𝕜 φ.implicitFunction.uncurry (f u, u.1) := by
    simpa [φ] using analyticAt_implicitFunction (φ := φ) (by simpa [φ] using hf)
      (by simpa [φ] using analyticAt_fst)
  exact analyticAt_snd.comp (hφ.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)

theorem exists_analytic_root [CompleteSpace 𝕜] {f : E × 𝕜 → 𝕜} {u : E × 𝕜}
    (hf : AnalyticAt 𝕜 f u) (hu : f u = 0)
    (h : deriv (fun z => f (u.1, z)) u.2 ≠ 0) :
    ∃ g : E → 𝕜, AnalyticAt 𝕜 g u.1 ∧ g u.1 = u.2 ∧
      (∀ᶠ w in 𝓝 u.1, f (w, g w) = 0) ∧
      ∀ᶠ v in 𝓝 u, f v = 0 ↔ g v.1 = v.2 := by
  have dfu := hf.hasStrictFDerivAt
  have hpartial : fderiv 𝕜 f u ∘L .inr 𝕜 E 𝕜 =
      ContinuousLinearEquiv.unitsEquivAut 𝕜 (.mk0 _ h) := by
    have hd : HasFDerivAt (fun z => f (u.1, z)) (fderiv 𝕜 f u ∘L .inr 𝕜 E 𝕜) u.2 :=
      hf.differentiableAt.hasFDerivAt.comp u.2 (hasFDerivAt_prodMk_right u.1 u.2)
    ext
    simp [hd.hasDerivAt.deriv]
  have if₂u : (fderiv 𝕜 f u ∘L .inr 𝕜 E 𝕜).IsInvertible := ⟨_, hpartial.symm⟩
  refine ⟨dfu.implicitFunctionOfProdDomain if₂u,
    analyticAt_implicitFunctionOfProdDomain dfu if₂u hf,
    eq_of_tendsto_nhds (dfu.tendsto_implicitFunctionOfProdDomain if₂u), ?_, ?_⟩
  · simpa [hu] using dfu.eventually_apply_implicitFunctionOfProdDomain if₂u
  · simpa [hu, eq_comm] using dfu.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂u

#print axioms exists_analytic_root

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
