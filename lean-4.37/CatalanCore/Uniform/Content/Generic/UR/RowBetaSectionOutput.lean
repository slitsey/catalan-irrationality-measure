module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaSectionCount
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCombLift
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

section

variable {K I X Y Z : Type*} [Field K] [Fintype I]
  [AddCommGroup X] [Module K X] [Module.Finite K X]
  [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
  [AddCommGroup Z] [Module K Z]

def betaSectionOutput (E : I → X →ₗ[K] Y) (L : I → Y →ₗ[K] Z) (W : I → Submodule K Z) :
    (betaSectionConditions E (fun s => (W s).comap (L s))).ker →ₗ[K] (∀ s, W s) := by
  let X₀ := (betaSectionConditions E (fun s => (W s).comap (L s))).ker
  apply LinearMap.pi
  intro s
  let f : X₀ →ₗ[K] Z := (L s).comp ((E s).comp X₀.subtype)
  apply f.codRestrict (W s)
  intro x
  have hx := (betaSectionConditions_mem E (fun s => (W s).comap (L s)) x.val).mp x.property
  exact hx s

theorem betaSectionOutput_apply (E : I → X →ₗ[K] Y) (L : I → Y →ₗ[K] Z)
    (W : I → Submodule K Z) (x : (betaSectionConditions E (fun s => (W s).comap (L s))).ker)
    (s : I) : (betaSectionOutput E L W x s : Z) = L s (E s x.val) := rfl

theorem betaSectionOutput_injective (E : I → X →ₗ[K] Y) (L : I → Y →ₗ[K] Z)
    (W : I → Submodule K Z) (hE : Function.Injective (fun x : X => fun s => E s x))
    (hL : ∀ s, Function.Injective (L s)) : Function.Injective (betaSectionOutput E L W) := by
  intro x y h
  apply Subtype.ext
  apply hE
  funext s
  apply hL s
  have he := congrArg (fun t : ∀ s, W s => (t s : Z)) h
  simpa only [betaSectionOutput_apply] using he

theorem betaSectionOutput_lift_count {V Q : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Module.Finite K Z] [AddCommGroup Q] [Module K Q]
    (E : I → X →ₗ[K] Y) (L : I → Y →ₗ[K] Z) (W : I → Submodule K Z)
    (B : V →ₗ[K] (∀ s, W s)) (G : V →ₗ[K] Q)
    (hB : Function.Surjective B) (hE : Function.Injective (betaSectionOutput E L W))
    (hG : ∀ v, B v ∈ (betaSectionOutput E L W).range → G v = 0) :
    Module.finrank K B.ker +
      Module.finrank K (betaSectionConditions E (fun s => (W s).comap (L s))).ker ≤
      Module.finrank K G.ker := by
  exact betaCombLift_count B (betaSectionOutput E L W) G hB hE hG

end

end CatalanCore.Uniform.Content.Generic.UR
