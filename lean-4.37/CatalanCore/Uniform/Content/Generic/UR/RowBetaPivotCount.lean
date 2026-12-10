module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaGlobalJets

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Module

section

variable {k V W ℓ t ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Fintype ℓ] [Fintype t]

/-- A degree condition on a top covector follows from the conditions
on all the lower covectors in its relation, evaluated at the same node. -/
theorem betaTopJet_zero (w : ℓ → k) (L : t → W →ₗ[k] k) (Lt : W →ₗ[k] k)
    (c : t → k) (v : ℓ → W)
    (hrel : ∀ s : ℓ, Lt (v s) = ∑ j, c j * L j (v s))
    (hzero : ∀ j, ∑ s, w s * L j (v s) = 0) : (∑ s, w s * Lt (v s)) = 0 := by
  simp_rw [hrel, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have he (s : ℓ) : w s * (c j * L j (v s)) = c j * (w s * L j (v s)) := by ring
  simp_rw [he]
  rw [← Finset.mul_sum, hzero j, mul_zero]

def betaJetRestrict (T : V →ₗ[k] (ι → k)) (kept : Finset ι) : V →ₗ[k] (kept → k) :=
  LinearMap.pi fun i => (LinearMap.proj i.val).comp T

/-- Independent top-covector eliminations save every removed degree
equation provided their relations recover the full system on the kernel. -/
theorem betaJetCount_of_restrict (T : V →ₗ[k] (ι → k)) (kept : Finset ι)
    (h : ∀ v, (∀ i ∈ kept, T v i = 0) → T v = 0) :
    finrank k V - kept.card ≤ finrank k (LinearMap.ker T) := by
  let R := betaJetRestrict T kept
  have hKer : LinearMap.ker R = LinearMap.ker T := by
    ext v
    simp only [LinearMap.mem_ker]
    constructor
    · intro hv
      apply h v
      intro i hi
      exact congrFun hv ⟨i, hi⟩
    · intro hv
      funext i
      exact congrFun hv i.val
  have hr := R.finrank_range_add_finrank_ker
  have hd := Submodule.finrank_le (LinearMap.range R)
  rw [Module.finrank_pi, Fintype.card_coe] at hd
  rw [hKer] at hr
  omega

end

end CatalanCore.Uniform.Content.Generic.UR
