module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPivotCount
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Module Finset

section

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V] [Fintype I]

def betaPriorCovectors (L : Fin 4 → Module.Dual k V) (node : Fin 4 → Bool) (j : Fin 4) :
    Submodule k (Module.Dual k V) :=
  Submodule.span k {ell | ∃ i : Fin 4, i.val < j.val ∧ node i = node j ∧ L i = ell}

def betaKeptJetSlots (kept : Finset (Fin 4)) (m : Fin 4 → ℕ) : Finset (Σ j, Fin (m j)) :=
  kept.sigma fun _ => Finset.univ

/-- GC2's same-node elimination. The earlier covectors have at least
the same jet order. If a top covector is dependent modulo Θ, every one
of its degree equations is redundant. -/
theorem betaPivotOrder_count (W : I → Submodule k V) (Θ : Submodule k (Module.Dual k V))
    (L : Fin 4 → Module.Dual k V) (node : Fin 4 → Bool) (m : Fin 4 → ℕ)
    (w : Bool → ℕ → I → k) (kept : Finset (Fin 4))
    (hW : ∀ i, W i ≤ Θ.dualCoannihilator)
    (horder : ∀ i j : Fin 4, i.val < j.val → node i = node j → m j ≤ m i)
    (hpivot : ∀ j ∉ kept, L j ∈ Θ ⊔ betaPriorCovectors L node j) :
    (∑ i, finrank k (W i)) - ∑ j ∈ kept, m j ≤
      finrank k (LinearMap.ker (betaGlobalJetMap W L m (fun a => w (node a.1) a.2.val))) := by
  classical
  let T := betaGlobalJetMap W L m (fun a => w (node a.1) a.2.val)
  have hc : (betaKeptJetSlots kept m).card = ∑ j ∈ kept, m j := by
    simp [betaKeptJetSlots, card_sigma]
  rw [← Module.finrank_pi_fintype, ← hc]
  apply betaJetCount_of_restrict T (betaKeptJetSlots kept m)
  intro v hv
  have ht (a : Σ j, Fin (m j)) := betaGlobalJetMap_apply W L m (fun a => w (node a.1) a.2.val) v a
  have hz : ∀ n, ∀ j : Fin 4, j.val = n → ∀ r : Fin (m j), T v ⟨j,r⟩ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro j hj r
      by_cases hkeep : j ∈ kept
      · exact hv ⟨j,r⟩ (Finset.mem_sigma.mpr ⟨hkeep, mem_univ _⟩)
      · let t : V := ∑ s, w (node j) r.val s • (v s : V)
        let K := LinearMap.ker (Module.Dual.eval k V t)
        have hΘ : Θ ≤ K := by
          intro ell hell
          rw [LinearMap.mem_ker, Module.Dual.eval_apply]
          simp only [t, map_sum, map_smul, smul_eq_mul]
          apply sum_eq_zero
          intro s _
          rw [(Submodule.mem_dualCoannihilator (v s : V)).mp (hW s (v s).property) ell hell, mul_zero]
        have hL : betaPriorCovectors L node j ≤ K := by
          apply Submodule.span_le.mpr
          rintro ell ⟨i, hi, hnode, rfl⟩
          let q : Fin (m i) := ⟨r.val, r.isLt.trans_le (horder i j hi hnode)⟩
          have hh := ih i.val (hj ▸ hi) i rfl q
          change (L i) t = 0
          simp only [t, map_sum, map_smul, smul_eq_mul]
          simpa only [T, ht ⟨i,q⟩, hnode, q] using hh
        have hT := (sup_le hΘ hL) (hpivot j hkeep)
        rw [LinearMap.mem_ker, Module.Dual.eval_apply] at hT
        simpa only [t, map_sum, map_smul, smul_eq_mul, T, ht ⟨j,r⟩] using hT
  funext a
  exact hz a.1.val a.1 rfl a.2

end

end CatalanCore.Uniform.Content.Generic.UR
