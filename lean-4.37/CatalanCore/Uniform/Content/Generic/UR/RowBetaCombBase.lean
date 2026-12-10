module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCoordinateMasks
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPooledCount

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix Module

noncomputable section

variable {p : ℕ} {K : Type*} [Field K]

def betaCombSignScalar (K : Type*) [Field K] (s : Fin p) (j : Fin 4) : K :=
  if j = 3 then (-1 : K)^s.val else 1

def betaCombSign (K : Type*) [Field K] (s : Fin p) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  LinearMap.pi fun j => betaCombSignScalar K s j • LinearMap.proj j

theorem betaCombSign_apply (s : Fin p) (v : Fin 4 → K) (j : Fin 4) :
    betaCombSign K s v j = betaCombSignScalar K s j*v j := rfl

theorem betaCombSignScalar_mul (s : Fin p) (j : Fin 4) :
    betaCombSignScalar K s j*betaCombSignScalar K s j = 1 := by
  unfold betaCombSignScalar
  split_ifs
  · rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  · exact one_mul _

theorem betaCombSign_injective (s : Fin p) : Function.Injective (betaCombSign K s) := by
  intro u v h
  funext j
  have he := congrArg (betaCombSignScalar K s j * ·) (congrFun h j)
  simpa only [betaCombSign_apply,← mul_assoc,betaCombSignScalar_mul,one_mul] using he

def betaCombDegreeLayer (U : Submodule K (Fin 4 → K)) (b : Fin 4 → ℕ) (d : Fin p) :
    Submodule K U :=
  (betaCoordinateMask (univ.filter fun j : Fin 4 => d.val < b j)).comap U.subtype

def betaCombAllow (U W : Submodule K (Fin 4 → K)) (s : Fin p) : Submodule K U :=
  W.comap ((betaCombSign K s).comp U.subtype)

def betaCombPooledOutput {C J : Type*} [Fintype J]
    (M : Matrix (C ⊕ Fin 4) J K) : (J → K) →ₗ[K] (Fin 4 → K) :=
  LinearMap.pi (betaPooledCovector M)


end

end CatalanCore.Uniform.Content.Generic.UR
