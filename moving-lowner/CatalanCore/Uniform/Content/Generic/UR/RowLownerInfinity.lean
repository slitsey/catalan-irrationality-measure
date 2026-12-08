module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerReadLevel

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL

section

variable {k : Type*} [Field k] {h p : ℕ}

/-- Projection onto the coordinates outside one residue class. -/
def lownerOutsideClass (label : Fin h → Fin p) (σ : Fin p) :
    (Fin h → k) →ₗ[k] (Fin h → k) where
  toFun x i := if label i = σ then 0 else x i
  map_add' x y := by ext i; by_cases hi : label i = σ <;> simp [hi]
  map_smul' a x := by ext i; by_cases hi : label i = σ <;> simp [hi]

/-- The level space supported in one residue class. -/
def lownerLocalLevel (M : Matrix (Fin h) (Fin h) k) (label : Fin h → Fin p)
    (V : Fin h → k) (c : k) (σ : Fin p) : Submodule k (Fin h → k) :=
  lownerLevelSpace M label V c ⊓ LinearMap.ker (lownerOutsideClass label σ)

/-- The repaired level-infinity rule excludes classes that carry a
zero-load kernel on both sides. -/
def lownerInfinityGuard (M : Matrix (Fin h) (Fin h) k) (r c : Fin h → Fin p) : Prop :=
  ∀ σ, Module.finrank k (lownerLocalLevel M.transpose r (fun _ => 1) 0 σ) = 0 ∨
    Module.finrank k (lownerLocalLevel M c (fun _ => 1) 0 σ) = 0

noncomputable instance (M : Matrix (Fin h) (Fin h) k) (r c : Fin h → Fin p) :
    Decidable (lownerInfinityGuard M r c) := by
  unfold lownerInfinityGuard
  infer_instance

end

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)} {h p : ℕ}

/-- The level-infinity load is the ordinary unweighted sum on each
class. This candidate includes the repaired one-sided guard. -/
noncomputable def lownerInfinityRead (v : AddValuation K (WithTop ℤ))
    (A : Matrix (Fin h) (Fin h) R) (r c : Fin h → Fin p) : ℕ :=
  if lownerInfinityGuard (A.map (IsLocalRing.residue R)) r c then
    lownerLevelRead v A r c (fun _ => 1) (fun _ => 1) 0
  else 0

theorem lownerInfinityRead_sound (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (A : Matrix (Fin h) (Fin h) R) (r c : Fin h → Fin p) :
    (lownerInfinityRead v A r c : WithTop ℤ) ≤ v (A.map (algebraMap R K)).det := by
  unfold lownerInfinityRead
  split_ifs
  · exact lownerLevelRead_sound hϖ hP hvR A r c (fun _ => 1) (fun _ => 1) 0
  · exact v_det_nonneg (v := v) (A.map (algebraMap R K)) fun i j => hvR (A i j)

end
end CatalanCore.Uniform.Content.Generic.UR
