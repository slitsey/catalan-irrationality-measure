module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCombLayers
public import CatalanCore.Uniform.Content.Generic.TieCorank

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Module

section

variable {k V W X Z I : Type*} [Field k]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]
  [AddCommGroup X] [Module k X] [Module.Finite k X]
  [AddCommGroup Z] [Module k Z] [Fintype I]

/-- A comb section adds its dimension to the pointwise kernel
dimension, by taking the preimage of the section space. -/
theorem betaCombLift_count (B : V →ₗ[k] W) (E : X →ₗ[k] W) (G : V →ₗ[k] Z)
    (hB : Function.Surjective B) (hE : Function.Injective E)
    (hG : ∀ v : V, B v ∈ E.range → G v = 0) :
    finrank k B.ker + finrank k X ≤ finrank k G.ker := by
  let U := E.range.comap B
  have hu : U ≤ G.ker := fun v hv => LinearMap.mem_ker.mpr (hG v hv)
  have hm : U.map B = E.range := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro hw
      obtain ⟨v,rfl⟩ := hB w
      exact ⟨v,hw,rfl⟩
  have hk : U ⊓ B.ker = B.ker := by
    apply inf_eq_right.mpr
    intro v hv
    change B v ∈ E.range
    rw [LinearMap.mem_ker.mp hv]
    exact E.range.zero_mem
  have hd := CatalanCore.Uniform.Content.Generic.finrank_eq_map_add_inf_ker B U
  rw [hm,hk,LinearMap.finrank_range_of_inj hE] at hd
  have le := Submodule.finrank_mono hu
  omega

variable {Q : Type*} [AddCommGroup Q] [Module k Q] [Module.Finite k Q]

def betaFibreCovectorMap (F : I → Submodule k V) (L : V →ₗ[k] Q) :
    (∀ i, F i) →ₗ[k] (∀ i, (F i).map L) :=
  LinearMap.pi fun i =>
    (L.comp ((F i).subtype.comp (LinearMap.proj i))).codRestrict ((F i).map L)
      (fun v => ⟨v i,(v i).property,rfl⟩)

theorem betaFibreCovectorMap_surj (F : I → Submodule k V) (L : V →ₗ[k] Q) :
    Function.Surjective (betaFibreCovectorMap F L) := by
  classical
  intro w
  have ho (i : I) : ∃ v : F i, L (v : V) = (w i : Q) := by
    obtain ⟨v,hv,he⟩ := (w i).property
    exact ⟨⟨v,hv⟩,he⟩
  choose v hv using ho
  use v
  funext i
  exact Subtype.ext (hv i)

theorem betaFibreCovectorMap_ker_finrank (F : I → Submodule k V) (L : V →ₗ[k] Q) :
    finrank k (betaFibreCovectorMap F L).ker =
      ∑ i, (finrank k (F i)-finrank k ((F i).map L)) := by
  let B := betaFibreCovectorMap F L
  have hd := B.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (betaFibreCovectorMap_surj F L), finrank_top,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hd
  have hle (i : I) : finrank k ((F i).map L) ≤ finrank k (F i) := by
    have h := CatalanCore.Uniform.Content.Generic.finrank_eq_map_add_inf_ker L (F i)
    omega
  have hs : (∑ i, (finrank k (F i)-finrank k ((F i).map L))) +
      (∑ i, finrank k ((F i).map L)) = ∑ i, finrank k (F i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hle i))
  change finrank k B.ker = _
  omega

end

end CatalanCore.Uniform.Content.Generic.UR
