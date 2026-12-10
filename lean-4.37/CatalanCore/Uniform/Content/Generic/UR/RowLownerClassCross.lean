module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerEarlyBlocks

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix CatalanCore.Uniform.Content.Generic.HOL

section

variable {k ρ i j : Type*} [Field k] [Fintype ρ] [DecidableEq ρ]

/-- Retain exactly the entries of v from the selected class. -/
def lownerClassPart (label : i → ρ) (v : i → k) (s : ρ) : i → k :=
  fun a => if label a = s then v a else 0

theorem lownerClassCross_left (label : j → ρ) (v : j → k) (u : ρ → i → k)
    (a : i) (b : j) :
    (∑ s : ρ, vecMulVec (u s) (lownerClassPart label v s)) a b = u (label b) a * v b := by
  rw [Matrix.sum_apply, Finset.sum_eq_single (label b)]
  · simp [Matrix.vecMulVec_apply, lownerClassPart]
  · intro s _ hs
    simp [Matrix.vecMulVec_apply, lownerClassPart, Ne.symm hs]
  · simp

theorem lownerClassCross_right (label : i → ρ) (v : i → k) (u : ρ → j → k)
    (a : i) (b : j) :
    (∑ s : ρ, vecMulVec (lownerClassPart label v s) (u s)) a b = v a * u (label a) b := by
  rw [Matrix.sum_apply, Finset.sum_eq_single (label a)]
  · simp [Matrix.vecMulVec_apply, lownerClassPart]
  · intro s _ hs
    simp [Matrix.vecMulVec_apply, lownerClassPart, Ne.symm hs]
  · simp

/-- Projecting the input of a class-diagonal matrix projects the output
onto the same class. Column absorption solves may therefore be local. -/
theorem lownerClassPart_mulVec [Fintype j] (D : Matrix i j k) (row : i → ρ) (col : j → ρ)
    (hD : ∀ a b, row a ≠ col b → D a b = 0) (x : j → k) (s : ρ) :
    D *ᵥ lownerClassPart col x s = lownerClassPart row (D *ᵥ x) s := by
  ext a
  by_cases ha : row a = s
  · rw [show lownerClassPart row (D *ᵥ x) s a = (D *ᵥ x) a by simp [lownerClassPart, ha]]
    change (∑ b, D a b * lownerClassPart col x s b) = ∑ b, D a b * x b
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : col b = s
    · simp [lownerClassPart, hb]
    · have hz := hD a b (by simpa [ha, eq_comm] using hb)
      simp [hz]
  · rw [show lownerClassPart row (D *ᵥ x) s a = 0 by simp [lownerClassPart, ha]]
    change (∑ b, D a b * lownerClassPart col x s b) = 0
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : col b = s
    · simp [hD a b (by simpa [hb] using ha)]
    · simp [lownerClassPart, hb]

end

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

variable {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hpv : PAdicVal v p)
  (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
  (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
  (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
  (S : CauchyScheme) (F : CauchyFrame K) (hB : F.BulkRange p)
  (hκ : F.PolarDepth v (algebraMap R K ϖ) 1)

include hϖ hvR

/-- The actual early matrix has the cross couplings in L2, with one
outer product for each residue block on either side. -/
theorem lownerEarlyClassCross :
    let k := IsLocalRing.ResidueField R
    let row := lownerEarlyRows v S F p
    let col := lownerEarlyCols v S F p
    let eR := Equiv.sumCompl (· ∈ row)
    let eC := Equiv.sumCompl (· ∈ col)
    let M := lownerEarlyDigit hp hpv hP hR S F hB hκ
    let T := M.submatrix (fun i : ↥row => i.1) (fun j : ↥col => j.1)
    let D := M.submatrix (fun i : {i // i ∉ row} => i.1) (fun j : {j // j ∉ col} => j.1)
    let V := fun t (ht : t ∈ F.nodes) =>
      lownerResidue hR ((algebraMap R K ϖ) ^ 1 * F.f t) (hκ.1 t ht)
    let le (a : ZMod p) (i : ↥row) := ((a.val : k) - (F.xs i : k))⁻¹
    let re (a : ZMod p) (j : ↥col) := ((a.val : k) - (F.ys j : k))⁻¹
    let vr := lownerClassPart (fun i : {i // i ∉ row} => (F.xs i : ZMod p))
      (fun i : {i // i ∉ row} => V (F.xs i) (F.xs_mem_nodes i))
    let vc := lownerClassPart (fun j : {j // j ∉ col} => (F.ys j : ZMod p))
      (fun j : {j // j ∉ col} => V (F.ys j) (F.ys_mem_nodes j))
    M.submatrix eR eC = Matrix.fromBlocks T
      (∑ a : ZMod p, vecMulVec (le a) (vc a))
      (∑ a : ZMod p, vecMulVec (vr a) (re a)) D := by
  dsimp only
  let k := IsLocalRing.ResidueField R
  letI : CharP k p := lownerResidueChar hp (lownerPrime_irreducible hp hpv hϖ hP hvR)
  have hcast (t : ℤ) : ((t : ZMod p).val : k) = (t : k) := by
    rw [ZMod.natCast_val]
    exact map_intCast (ZMod.castHom (dvd_refl p) k) t
  ext (i | i) (j | j)
  · rfl
  · simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.submatrix_apply, lownerClassCross_left, hcast]
    simpa only [Int.cast_sub] using lownerEarlyDigit_mix_row hp hpv hP hR S F hB hκ hϖ hvR
      i.1 j.1 i.2 j.2
  · simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, Matrix.fromBlocks_apply₂₁,
      Matrix.submatrix_apply, lownerClassCross_right, hcast]
    simpa only [Int.cast_sub] using lownerEarlyDigit_mix_col hp hpv hP hR S F hB hκ hϖ hvR
      i.1 j.1 i.2 j.2
  · rfl

end
end CatalanCore.Uniform.Content.Generic.UR
