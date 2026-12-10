module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaActualPool
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFreeCoordinates
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaContactRoot
public import Mathlib.Algebra.Polynomial.Expand

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Finset

noncomputable section

/-- Assemble the coefficient functions at each residue into the
single polynomial that the digit system represents. -/
def betaPoolAssemblePoly (B p : ℕ) [hp : Fact p.Prime]
    (v : ℕ → Fin p → ZMod p) : (ZMod p)[X] :=
  betaCoefficientsIn (range (B*p)) fun i => v (i.val/p) ⟨i.val%p,Nat.mod_lt _ hp.out.pos⟩

theorem betaPoolAssemblePoly_coeff (B : ℕ) {p : ℕ} [hp : Fact p.Prime]
    (v : ℕ → Fin p → ZMod p) (u : ℕ) (s : Fin p) :
    (betaPoolAssemblePoly B p v).coeff (u*p+s) = if u < B then v u s else 0 := by
  have hdiv : (u*p+s.val)/p = u := by
    rw [Nat.mul_comm u p, Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt s.isLt, add_zero]
  have hmod : (u*p+s.val)%p = s.val := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt s.isLt]
  have hmem : u*p+s.val ∈ range (B*p) ↔ u<B := by
    rw [mem_range]
    constructor
    · intro h
      by_contra! hu
      exact (not_le_of_gt h) ((Nat.mul_le_mul_right p hu).trans (Nat.le_add_right _ _))
    · intro h
      have hm : (u+1)*p ≤ B*p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt h)
      rw [Nat.add_mul,Nat.one_mul] at hm
      omega
  rw [betaPoolAssemblePoly,betaCoefficientsIn_coeff]
  by_cases hu : u<B
  · rw [dif_pos (hmem.mpr hu),if_pos hu]
    rw [hdiv]
    congr 1
    exact Fin.ext hmod
  · rw [dif_neg (fun hh => hu (hmem.mp hh)),if_neg hu]

theorem betaPoolRoot_expand (p : ℕ) :
    Polynomial.expand (ZMod p) p (betaPoolRoot p) = betaToothContactRoot p := by
  rw [betaPoolRoot,betaToothContactRoot,map_pow,map_sub,map_one,map_pow,Polynomial.expand_X,← pow_mul]
  rw [Nat.mul_comm]

/-- A contact factor containing only powers of X^p acts tooth by
tooth and does not change the residue index. -/
theorem betaExpand_mul_tooth {K : Type*} [CommRing K] {p u s : ℕ}
    (hp : 0 < p) (hs : s < p) (R G : K[X]) :
    (Polynomial.expand K p R * G).coeff (u*p+s) =
      ∑ t ∈ range (u+1), R.coeff t * G.coeff ((u-t)*p+s) := by
  classical
  let B := R.natDegree+1
  have hpoly : Polynomial.expand K p R = ∑ t ∈ range B, C (R.coeff t)*X^(t*p) := by
    conv_lhs => rw [R.as_sum_range' B (by dsimp [B]; omega)]
    simp only [map_sum, map_monomial, Polynomial.expand_monomial, C_mul_X_pow_eq_monomial,
      Nat.mul_comm]
  rw [hpoly, Finset.sum_mul, finsetSum_coeff]
  let f := fun t => if t ≤ u then R.coeff t * G.coeff ((u-t)*p+s) else 0
  have hterm (t : ℕ) :
      (C (R.coeff t)*X^(t*p)*G).coeff (u*p+s) = f t := by
    rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']
    by_cases ht : t≤u
    · have he : t*p ≤ u*p+s := (Nat.mul_le_mul_right p ht).trans (Nat.le_add_right _ _)
      have hidx : u*p+s-t*p = (u-t)*p+s := by
        rw [Nat.sub_mul]
        have hh := Nat.mul_le_mul_right p ht
        omega
      simp [f,he,ht,hidx]
    · have hmul : (u+1)*p ≤ t*p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.add_mul,Nat.one_mul] at hmul
      have he : ¬t*p ≤ u*p+s := by omega
      simp [f,he,ht]
  simp only [hterm]
  calc
    _ = ∑ t ∈ range (max B (u+1)), f t := by
      apply sum_subset (range_mono (le_max_left _ _))
      intro t _ ht
      have he : R.coeff t = 0 := coeff_eq_zero_of_natDegree_lt (by
        dsimp [B] at ht
        simp only [mem_range] at ht
        omega)
      simp [f,he]
    _ = _ := by
      have h : (∑ t ∈ range (u+1), f t) = ∑ t ∈ range (max B (u+1)), f t := by
        apply sum_subset (range_mono (le_max_right _ _))
        intro t _ ht
        have he : ¬t≤u := by simp only [mem_range] at ht; omega
        simp [f,he]
      rw [← h]
      apply sum_congr rfl
      intro t ht
      simp [f,Nat.le_of_lt_succ (mem_range.mp ht)]

end

end CatalanCore.Uniform.Content.Generic.UR
