module

public import CatalanCore.Uniform.Content.Generic.HOL.Construct
public import CatalanCore.Uniform.Content.Generic.UR.LocalForm

@[expose] public section

/-!
# Correctness of the point part (spec §1.4; ledger entry C07)

`Construction.pointPart g` (partial-fraction coefficients `A_{a,l}(gR)` times the weight `w a l`) equals
the sum of step 1b's local Laurent forms `readJetU` at the points, with the same weight, on the germs of
the polynomial `g`.  So for a node family the equality `constructionForm = pointFormG ∘ polyGerms + infForm`
reduces to (i) `w a (t+1) = jetWeight …` (definitional bookkeeping, `fallInt_neg`) and (ii) the polynomial
part `Lc (polyPart (gR)) = infForm g`.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial CatalanCore.Uniform.Content.Generic.UR

noncomputable section

variable {K : Type*} [Field K]

theorem facSer_mul (δ : K) (hδ : δ ≠ 0) :
    (PowerSeries.X + PowerSeries.C δ) * facSer δ = 1 := by
  ext n
  cases n with
  | zero => simp [facSer, add_mul, hδ]
  | succ n =>
    simp only [facSer, add_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, if_false]
    have h : δ ^ (-(((n + 1 : ℕ) : ℤ) + 1)) * δ = δ ^ (-((n : ℤ) + 1)) := by
      have := zpow_add_one₀ hδ (-(((n + 1 : ℕ) : ℤ) + 1))
      rw [show -(((n + 1 : ℕ) : ℤ) + 1) + 1 = -((n : ℤ) + 1) by push_cast; ring] at this
      exact this.symm
    rw [pow_succ]
    linear_combination (-1 : K) ^ n * (-1) * h


theorem ofPS_facPow (δ : K) (hδ : δ ≠ 0) (o : ℤ) :
    HahnSeries.ofPowerSeries ℤ K (facPow δ o) =
      (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X + PowerSeries.C δ)) ^ o := by
  unfold facPow
  split_ifs with ho
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ho
    rw [Int.toNat_natCast, map_pow, zpow_natCast]
  · have hinv : HahnSeries.ofPowerSeries ℤ K (facSer δ) =
        (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X + PowerSeries.C δ))⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← map_mul, facSer_mul δ hδ, map_one]
    rw [map_pow, hinv]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, o = -(n : ℤ) := ⟨(-o).toNat, by omega⟩
    rw [hn, zpow_neg, zpow_natCast, inv_pow]
    simp [hn]

theorem single_one_zpow (o : ℤ) : (HahnSeries.single (1 : ℤ) (1 : K)) ^ o = HahnSeries.single o 1 := by
  have hn : ∀ n : ℕ, (HahnSeries.single (1 : ℤ) (1 : K)) ^ n = HahnSeries.single (n : ℤ) 1 := by
    intro n
    induction n with
    | zero => simp [← HahnSeries.single_zero_one]
    | succ n ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single]; simp [add_comm]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg o
  · rw [zpow_natCast, hn]
  · rw [zpow_neg, zpow_natCast, hn]
    apply inv_eq_of_mul_eq_one_left
    rw [HahnSeries.single_mul_single]
    simp [← HahnSeries.single_zero_one]


theorem locPoly_X_sub (a b : K) :
    locPoly a (Polynomial.X - Polynomial.C b) =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.X + PowerSeries.C (a - b)) := by
  unfold locPoly
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coe_taylorAlgHom,
    map_sub, Polynomial.taylor_X, Polynomial.taylor_C]
  congr 1
  simp [map_sub, map_add, Polynomial.coe_C, Polynomial.coe_X]
  ring

theorem locPoly_poly (a : K) (g : K[X]) :
    locPoly a g = HahnSeries.ofPowerSeries ℤ K (jetGerm a g) := by
  unfold locPoly
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coe_taylorAlgHom]
  congr 1
  try (ext i; simp [jetGerm])

/-- **The Laurent expansion of `g R` at a point of `pts`**: `u^{ord a} · U_a(u) · Γ_g(u)`. -/
theorem locHom_wtRF [CharZero K] (C : UR.Conf) (a : ℤ) (ha : a ∈ C.pts) (g : K[X]) :
    locHom (a : K) (algebraMap K[X] (RatFunc K) g * wtRF K C.pts C.ord) =
      HahnSeries.single (C.ord a) (1 : K) *
        HahnSeries.ofPowerSeries ℤ K (jetGerm (a : K) g * C.Ureg a) := by
  have h1 : locHom (a : K) (wtRF K C.pts C.ord) =
      HahnSeries.single (C.ord a) (1 : K) * HahnSeries.ofPowerSeries ℤ K (C.Ureg a) := by
    unfold wtRF
    rw [map_prod]
    rw [← Finset.mul_prod_erase C.pts _ ha]
    congr 1
    · rw [map_zpow₀, locHom_algebraMap, locPoly_X_sub, sub_self, map_zero, add_zero,
        HahnSeries.ofPowerSeries_X, single_one_zpow]
    · unfold Conf.Ureg
      rw [map_prod]
      refine Finset.prod_congr rfl fun b hb => ?_
      have hba : (a : K) - b ≠ 0 := by
        have : a ≠ b := fun h => (Finset.ne_of_mem_erase hb) h.symm
        intro h
        apply this
        exact_mod_cast sub_eq_zero.mp h
      rw [map_zpow₀, locHom_algebraMap, locPoly_X_sub, ofPS_facPow _ (by exact_mod_cast hba)]
      push_cast; rfl
  rw [map_mul, h1, locHom_algebraMap, locPoly_poly, map_mul]
  ring

/-- The `l`-th Laurent coefficient (`1 ≤ l ≤ m`) of `g R` at a pole of order `m`. -/
theorem Acoef_eq [CharZero K] (C : UR.Conf) (a : ℤ) (ha : a ∈ C.pts) (g : K[X]) (l : ℕ)
    (hl1 : 1 ≤ l) (hl : l ≤ (-(C.ord a)).toNat) :
    Acoef (algebraMap K[X] (RatFunc K) g * wtRF K C.pts C.ord) a l =
      PowerSeries.coeff ((-(C.ord a)).toNat - l) (jetGerm (a : K) g * C.Ureg a) := by
  unfold Acoef laurCoeff
  rw [locExp_eq_locHom, locHom_wtRF C a ha g, coeff_single_mul_ofPS]
  rw [if_pos (by omega)]
  have hn : (-(l : ℤ) - C.ord a).toNat = (-(C.ord a)).toNat - l := by omega
  rw [hn]

/-- **The point part is the sum of the local Laurent forms `readJetU`** of step 1b, with the weight `w`. -/
theorem pointPart_eq_readJet [CharZero K] (C : Construction K) (win : ℤ → ℕ) (g : K[X]) :
    C.pointPart g = ∑ a ∈ C.pts, readJetU (poleOrdC C.ord a) (fun t => C.w a (t + 1))
      (UR.Conf.Ureg (⟨C.pts, C.ord, win⟩ : UR.Conf) a) (jetGerm (a : K) g) := by
  unfold Construction.pointPart
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [readJetU_apply]
  have : ∑ l ∈ Finset.Icc 1 (poleOrdC C.ord a),
      Acoef (algebraMap K[X] (RatFunc K) g * wtRF K C.pts C.ord) a l * C.w a l =
      ∑ t ∈ Finset.range (poleOrdC C.ord a),
        Acoef (algebraMap K[X] (RatFunc K) g * wtRF K C.pts C.ord) a (t + 1) * C.w a (t + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun l => Acoef (algebraMap K[X] (RatFunc K) g *
      wtRF K C.pts C.ord) a l * C.w a l) 0 (poleOrdC C.ord a) 1]
    rfl
  rw [this]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_range.mp ht
  rw [Acoef_eq (⟨C.pts, C.ord, win⟩ : UR.Conf) a ha g (t + 1) (by omega) (by simpa [poleOrdC] using ht'), mul_comm,
    PowerSeries.coeff_mul]
  congr 1
  refine Finset.sum_congr ?_ fun x _ => mul_comm _ _
  have hn : poleOrdC C.ord a - (t + 1) = poleOrdC C.ord a - 1 - t := by omega
  show Finset.HasAntidiagonal.antidiagonal ((-(C.ord a)).toNat - (t + 1)) =
    Finset.HasAntidiagonal.antidiagonal (poleOrdC C.ord a - 1 - t)
  rw [← hn]; rfl


theorem fallInt_neg (l J : ℕ) :
    fallInt (-(l : ℤ)) J = (-1) ^ J * ((J.factorial * (l + J - 1).choose J : ℕ) : ℤ) := by
  unfold fallInt
  have h1 : ∀ i ∈ Finset.range J, (-(l : ℤ) - i) = (-1) * ((l + i : ℕ) : ℤ) := by
    intro i _; push_cast; ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  congr 1
  rw [← Nat.ascFactorial_eq_factorial_mul_choose', Nat.ascFactorial_eq_prod_range]
  push_cast; rfl

/-- A single-order node family (`jet = D^J`) with the Lean normalisation: scalar `J!`. -/
def NodeData.single (c : ℤ → K) (Ω : ℤ → ℕ → K) (k0 : ℤ) (J : ℕ) : NodeData K where
  c := c
  Ω := Ω
  k0 := k0
  scalar := (J.factorial : K)
  jet := ⟨J, fun j => if (j : ℕ) = J then 1 else 0⟩

theorem winSum_eq_hrat (c : ℤ → K) (a : ℤ) (N s : ℕ) : winSum c a N s = hrat c a N s := by
  unfold winSum hrat
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- **The node weight is step 1b's `jetWeight`** (Ω form): bookkeeping of `J!` and `(-1)^J C(l+J-1, J)`. -/
theorem NodeData.single_weight (c : ℤ → K) (Ω : ℤ → ℕ → K) (k0 : ℤ) (J : ℕ) (a : ℤ) (t : ℕ) :
    (NodeData.single c Ω k0 J).weight a (t + 1) = jetWeight J Ω c a (k0 - 1 - a).toNat t := by
  unfold NodeData.weight NodeData.single jetWeight
  simp only
  rw [Finset.sum_eq_single (Fin.last J)]
  · have hf := fallInt_neg (t + 1) J
    have e : -((1 : ℤ) + (t : ℤ)) = -(((t + 1 : ℕ)) : ℤ) := by push_cast; ring
    rw [e, hf]
    simp only [Fin.val_last, if_true, one_mul, jetCoeff]
    rw [show t + 1 + J = J + 1 + t by ring, winSum_eq_hrat]
    push_cast
    ring
  · intro j _ hj
    have : (j : ℕ) ≠ J := fun h => hj (Fin.ext (by simpa using h))
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

end

end CatalanCore.Uniform.Content.Generic.HOL
