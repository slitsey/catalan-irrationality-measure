module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCombLift
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaJetBound
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Module Polynomial

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]

def betaCombResidue (K : Type*) [Field K] [Algebra (ZMod p) K] (s : Fin p) : K :=
  algebraMap (ZMod p) K (s.val : ZMod p)

private theorem betaCombResidue_injective : Function.Injective (betaCombResidue K (p := p)) := by
  intro s t h
  have he := (algebraMap (ZMod p) K).injective h
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt s.isLt,ZMod.val_natCast_of_lt t.isLt] using
    (congrArg (fun x : ZMod p => x.val) he)

/-- Evaluating the finite degree layers at all p distinct residues
is injective, also over the fraction field of the generic pool. -/
theorem betaCombEvaluate_injective (U : Type*) [AddCommGroup U] [Module K U] [Module.Finite K U]
    (d : Fin p → Submodule K U) (B : U →ₗ[K] (Fin 4 → K)) (hB : Function.Injective B) :
    Function.Injective (LinearMap.pi (fun s : Fin p => betaCombEvaluate d (betaCombResidue K s) (LinearMap.id))) := by
  classical
  let L := LinearMap.pi (fun s : Fin p => betaCombEvaluate d (betaCombResidue K s) (LinearMap.id))
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro v hv
  have hz := LinearMap.mem_ker.mp hv
  have hmono (j : Fin 4) :
      let Q : K[X] := ∑ i : Fin p, monomial i.val (B (v i : U) j)
      Q = 0 := by
    let Q : K[X] := ∑ i : Fin p, monomial i.val (B (v i : U) j)
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q (betaCombResidue_injective (p:=p) (K:=K))
    · intro s
      have hh := congrFun hz s
      change betaCombEvaluate d (betaCombResidue K s) LinearMap.id v = 0 at hh
      rw [betaCombEvaluate_apply,LinearMap.id_apply] at hh
      have he := congrArg (fun u : U => B u j) hh
      simpa only [Q,eval_finsetSum,eval_monomial,map_sum,map_smul,smul_eq_mul,
        Finset.sum_apply,Pi.smul_apply,map_zero,Pi.zero_apply,mul_comm] using he
    · rw [Fintype.card_fin]
      exact (natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_monomial_le _).trans (by have := i.isLt; omega : i.val ≤ p-1)).trans_lt
        (by have := hp.out.pos; omega)
  rw [Submodule.mem_bot]
  funext i
  apply Subtype.ext
  apply hB
  funext j
  have hh := congrArg (fun F : K[X] => F.coeff i.val) (hmono j)
  simp only [finsetSum_coeff,coeff_zero,coeff_monomial,Finsupp.single_apply] at hh
  have hcoeff (a : Fin p) :
      (if a.val = i.val then B (v a : U) j else 0) = if a = i then B (v a : U) j else 0 := by
    by_cases h : a = i
    · simp [h]
    · have hn : a.val ≠ i.val := fun h' => h (Fin.ext h')
      simp [h,hn]
  simpa only [hcoeff,Finset.sum_ite_eq',Finset.mem_univ,if_true,Submodule.coe_zero,LinearMap.map_zero,
    Pi.zero_apply] using hh

private def betaCombFinEquiv : Fin p ≃ ZMod p where
  toFun s := (s.val : ZMod p)
  invFun x := ⟨x.val,ZMod.val_lt x⟩
  left_inv s := Fin.ext (ZMod.val_natCast_of_lt s.isLt)
  right_inv x := ZMod.natCast_zmod_val x

theorem betaCombResidue_moment (j : ℕ) (hj : j < p-1) :
    ∑ s : Fin p, (betaCombResidue K s)^j = 0 := by
  have h : ∑ s : Fin p, (s.val : ZMod p)^j = 0 :=
    (Equiv.sum_comp betaCombFinEquiv (fun x : ZMod p => x^j)).trans (betaFieldMoment_lower j hj)
  simpa only [betaCombResidue,map_pow,map_sum,map_zero] using congrArg (algebraMap (ZMod p) K) h

/-- A degree budget for one output coordinate gives exactly the
vanishing unsigned monomial moments needed by its packet. -/
theorem betaCombDegree_moment (b : ℕ) (hb : b ≤ p) (a : Fin p → K)
    (ha : ∀ i : Fin p, b ≤ i.val → a i = 0) (j : ℕ) (hj : j < p-b) :
    ∑ s : Fin p, (betaCombResidue K s)^j * ∑ i : Fin p, a i*(betaCombResidue K s)^i.val = 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_eq_zero
  intro i _
  by_cases hi : b ≤ i.val
  · simp [ha i hi]
  · have hh : j+i.val < p-1 := by omega
    have he (s : Fin p) : (betaCombResidue K s)^j * (a i*(betaCombResidue K s)^i.val) =
        a i*(betaCombResidue K s)^(j+i.val) := by rw [pow_add]; ring
    simp only [he, ← Finset.mul_sum, betaCombResidue_moment (K:=K) _ hh, mul_zero]

end

end CatalanCore.Uniform.Content.Generic.UR
