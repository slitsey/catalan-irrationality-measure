/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Adapted from the evenly-covered root-space proof in
TauCeti/Analysis/Polynomial/SimpleRoots/Covering.lean.
-/
module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Local

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Polynomial Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem evenlyCovered_roots {B : Type*} [TopologicalSpace B] (Q : B → ℂ → Prop)
    {b₀ : B} {U : Set B} (hU : IsOpen U) (hb₀ : b₀ ∈ U) (σ : Fin 4 → B → ℂ)
    (hσc : ∀ i, ContinuousOn (σ i) U)
    (hσ : ∀ b ∈ U, Function.Injective (fun i => σ i b) ∧ ∀ z, Q b z ↔ ∃ i, σ i b = z) :
    IsEvenlyCovered (fun q : {q : B × ℂ // Q q.1 q.2} => q.val.1) b₀ (Fin 4) := by
  classical
  set f := fun q : {q : B × ℂ // Q q.1 q.2} => q.val.1
  choose idx hidx using fun q : f ⁻¹' U => ((hσ _ q.property).2 q.val.val.2).mp q.val.property
  have hidx_iff : ∀ q i, idx q = i ↔ σ i q.val.val.1 = q.val.val.2 := fun q i =>
    ⟨fun h => h ▸ hidx q, fun h => (hσ _ q.property).1 ((hidx q).trans h.symm)⟩
  have hσq : ∀ i, Continuous fun q : f ⁻¹' U => σ i q.val.val.1 := fun i =>
    (hσc i).comp_continuous (by fun_prop) fun q => q.property
  have hidx_cont : Continuous idx := by
    refine continuous_discrete_rng.mpr fun i => ?_
    have he : idx ⁻¹' {i} = ⋂ a, {q | a ≠ i → σ a q.val.val.1 ≠ q.val.val.2} := by
      ext q
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_setOf_eq]
      constructor
      · rintro rfl a ha heq
        exact ha ((hσ _ q.property).1 (heq.trans (hidx q).symm))
      · intro h
        by_contra hne
        exact h _ hne (hidx q)
    rw [he]
    refine isOpen_iInter_of_finite fun a => ?_
    by_cases ha : a = i
    · simp [ha]
    · simpa [ha] using isOpen_ne_fun (hσq a) (by fun_prop)
  refine ⟨inferInstance, U, hb₀, hU, hU.preimage (by fun_prop), {
    toFun q := (⟨q.val.val.1, q.property⟩, idx q)
    invFun p := ⟨⟨(p.1.val, σ p.2 p.1.val), ((hσ _ p.1.property).2 _).mpr ⟨p.2, rfl⟩⟩, p.1.property⟩
    left_inv q := Subtype.ext (Subtype.ext (Prod.ext rfl (hidx q)))
    right_inv p := Prod.ext rfl ((hidx_iff _ _).mpr rfl)
    continuous_toFun := by fun_prop
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      refine (continuous_subtypeVal.comp continuous_fst).prodMk ?_
      exact continuous_prod_of_discrete_right.mpr fun i =>
        (hσc i).comp_continuous continuous_subtypeVal fun x => x.property
  }, fun _ => rfl⟩

theorem quartic_root_covering {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {U : Set ℂ}
    (hU : ∀ z ∈ U, 0 < z.im ∧ z ≠ d.w) :
    IsCoveringMap (fun q : {q : U × ℂ // d.G q.2 q.1 = 0} => q.val.1) := by
  intro b
  obtain ⟨V, hV, hbV, f, hfa, hfr⟩ := local_enumeration h (hU b b.property).1 (hU b b.property).2
  let W : Set U := Subtype.val ⁻¹' V
  have hW : IsOpen W := hV.preimage continuous_subtypeVal
  have hbW : b ∈ W := hbV
  apply (evenlyCovered_roots (fun (t : U) y => d.G y t = 0) hW hbW (fun i t => f i t) ?_ ?_).to_isEvenlyCovered_preimage
  · intro i
    exact (hfa i).continuousOn.comp continuous_subtypeVal.continuousOn (fun _ hx => hx)
  · intro t ht
    exact hfr t ht

#print axioms quartic_root_covering

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
