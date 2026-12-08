module

public import CatalanCore.Uniform.Content.Generic.UR.FrameBSum
public import CatalanCore.Uniform.Content.Generic.UR.GaussField

@[expose] public section

/-!
# The Gauss constant of the frame-B class form: `v(Ξ) ≥ J + 1` ([DNJ] R3, row L4)

`Ξ = Λ'((y + 1)^{-(J+1)}) = Z 1 J` is the constant of the pole `-1` (the early pole of every class).  The
anchor relation `cAnch · Z 1 J + Rreg = target` (`frameZ_anchor`, relation (4.1) of the spec) gives
`Ξ = cAnch⁻¹ (target − Rreg)`: `target` is integral (integral free constants, `z` a unit), `Rreg` is the
contribution of the regular classes (measure norm ≤ 1 on `D^J` of a unit-denominator function, hence
`‖μ(D^J f)‖ ≤ p^{-J}`, against the factor `p^{-J}`), and `v(cAnch⁻¹) = J + 1`.
Say μ, never B, for the measure bound.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.TheoremD
open CatalanCore.Uniform.Content.Generic.TheoremD.Existence
open CatalanCore.Uniform.Content.Generic.UR.GaussField

section Gauss
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  {w : AddValuation K (WithTop ℤ)}

lemma gc_nonneg (hG : GaussCompat p w) {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    0 ≤ w (algebraMap ℚ_[p] K x) := by
  have := hG x 0 (by simpa using hx)
  simpa using this

lemma l4g_eval_smul_pp (e b x : ℚ_[p]) (j : ℕ) (hx : x ≠ b) :
    RatFunc.eval (RingHom.id ℚ_[p]) x (e • pp b j) = e * ((x - b) ^ (j + 1))⁻¹ := by
  have hq : ((Polynomial.X - Polynomial.C b) ^ (j + 1)).eval x ≠ 0 := by
    simp [sub_eq_zero, hx]
  have : e • pp b j = algebraMap _ (RatFunc ℚ_[p]) (Polynomial.C e) /
      algebraMap _ _ ((Polynomial.X - Polynomial.C b) ^ (j + 1)) := by
    rw [RatFunc.smul_eq_C_mul, pp_eq_div, ← RatFunc.algebraMap_C, map_one, mul_div_assoc', mul_one]
  rw [this, eval_div_of_ne' _ _ x hq]
  simp [div_eq_mul_inv]

lemma l4g_iter_smul (c : ℚ_[p]) (g : RatFunc ℚ_[p]) (J : ℕ) :
    ratD^[J] (c • g) = c • ratD^[J] g := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Function.iterate_succ_apply', ih, ratD_smul, Function.iterate_succ_apply']

lemma l4g_norm_nuQ_zero {J : ℕ} (hJ : J < p) : ‖nuQ (p := p) J 0‖ = 1 := by
  unfold nuQ
  rw [norm_prod]
  refine Finset.prod_eq_one fun i hi => ?_
  have hi' : i < J := Finset.mem_range.1 hi
  rw [norm_neg]
  have : (((0 + i : ℕ) : ℚ_[p]) + 1) = ((i + 1 : ℕ) : ℚ_[p]) := by push_cast; ring
  rw [this, Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 (fun hd =>
    absurd (Nat.le_of_dvd (Nat.succ_pos i) hd) (by omega))

lemma l4g_norm_cAnch {z : ℚ_[p]} (hz : ‖z‖ = 1) {J : ℕ} (hJ : J < p) :
    ‖cAnch p z J 0‖ = (p : ℝ) ^ (J + 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  unfold cAnch
  rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, norm_pow, norm_pow,
    Padic.norm_p, hz, l4g_norm_nuQ_zero hJ]
  simp only [one_pow, mul_one, inv_inv, zero_add, pow_one]
  rw [pow_succ, inv_pow, inv_inv]

lemma l4g_norm_cAnch_inv {z : ℚ_[p]} (hz : ‖z‖ = 1) {J : ℕ} (hJ : J < p) :
    ‖(cAnch p z J 0)⁻¹‖ = (p : ℝ) ^ (-((J : ℤ) + 1)) := by
  rw [norm_inv, l4g_norm_cAnch hz hJ, zpow_neg, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, zpow_natCast]

lemma l4g_norm_sub (k : ℕ) (hk : k + 1 < p) (x : ℤ_[p]) :
    ‖(x : ℚ_[p]) - (((-1 : ℤ) : ℚ_[p]) - k) / p‖ = p := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have e : (x : ℚ_[p]) - (((-1 : ℤ) : ℚ_[p]) - k) / p =
      ((p : ℚ_[p]) * x + ((k + 1 : ℕ) : ℚ_[p])) / p := by
    field_simp
    push_cast
    ring
  have h1 : ‖((k + 1 : ℕ) : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 (fun hd =>
      absurd (Nat.le_of_dvd (Nat.succ_pos k) hd) (by omega))
  have hx1 : ‖(x : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one x
  have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have h2 : ‖(p : ℚ_[p]) * x‖ < 1 := by
    rw [norm_mul, Padic.norm_p]
    calc (p : ℝ)⁻¹ * ‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hx1 (inv_nonneg.2 hpr.le)
      _ < 1 := by rw [mul_one]; exact hpinv
  rw [e, norm_div, Padic.add_eq_max_of_ne (by rw [h1]; exact h2.ne), h1,
    max_eq_right h2.le, Padic.norm_p, one_div, inv_inv]

lemma l4g_norm_eval (k : ℕ) (hk : k + 1 < p) {J : ℕ} (hJ : J < p) (x : ℤ_[p]) :
    ‖RatFunc.eval (RingHom.id ℚ_[p]) (x : ℚ_[p])
      (ratD^[J] (classSub p k (pp (((-1 : ℤ)) : ℚ_[p]) 0)))‖ ≤ (p : ℝ) ^ (-(J : ℤ)) := by
  have hn := l4g_norm_sub k hk x
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hne : (x : ℚ_[p]) ≠ (((-1 : ℤ) : ℚ_[p]) - k) / p := fun h => by
    rw [h, sub_self, norm_zero] at hn
    linarith
  rw [classSub_pp k (-1), ← RatFunc.smul_eq_C_mul, l4g_iter_smul, ratD_iter_pp', smul_smul,
    l4g_eval_smul_pp _ _ _ _ hne]
  refine le_of_eq ?_
  rw [norm_mul, norm_mul, norm_inv, Padic.norm_p, l4g_norm_nuQ_zero hJ, norm_inv, norm_pow, hn,
    zpow_neg, zpow_natCast]
  field_simp
  ring

lemma Rreg_nonneg (hG : GaussCompat p w) (v : ℤ_[p]) (hv : IsUnit (1 - v)) {z : ℚ_[p]}
    (hz : ‖z‖ = 1) {J : ℕ} (hJ : J < p) : 0 ≤ w (Rreg v hv z J 0 : K) := by
  unfold Rreg
  refine AddValuation.map_le_sum w fun k hk => ?_
  have hk' : k + 1 < p := by
    have := Finset.mem_range.1 hk
    have := hp.out.pos
    omega
  have hreg := classSub_pp_reg (p := p) hk' 0 J
  rw [dif_pos hreg, Algebra.smul_def, Algebra.smul_def, mul_one, ← map_mul]
  refine gc_nonneg hG ?_
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hmu : ‖muReg v hv ⟨_, hreg⟩‖ ≤ (p : ℝ) ^ (-(J : ℤ)) :=
    muReg_norm_le v hv ⟨_, hreg⟩ _ (by positivity) (fun x => l4g_norm_eval k hk' hJ x)
  have hinv : (((p : ℝ)⁻¹) ^ J)⁻¹ = (p : ℝ) ^ J := by rw [inv_pow, inv_inv]
  rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, Padic.norm_p, hz, hinv]
  calc (p : ℝ) ^ J * 1 ^ k * ‖muReg v hv ⟨_, hreg⟩‖ ≤ (p : ℝ) ^ J * 1 ^ k * (p : ℝ) ^ (-(J : ℤ)) := by
        gcongr
    _ = 1 := by
        rw [zpow_neg, zpow_natCast, one_pow, mul_one]
        field_simp

lemma frameTarget_nonneg (hG : GaussCompat p w) {z : ℚ_[p]} (hz : ‖z‖ = 1) (J : ℕ) (X' : ℕ → K)
    (hX : ∀ s, 0 ≤ w (X' s)) : 0 ≤ w (frameTarget z J X' 0) := by
  unfold frameTarget jetWeight
  have hh : hrat (cz K z) (-1) 0 (J + 1 + 0) = 0 := by simp [hrat]
  rw [hh, sub_zero, AddValuation.map_mul]
  have h1 : 0 ≤ w (((fallInt (-(1 + ((0 : ℕ) : ℤ))) J : ℤ) : K)) := by
    have : (((fallInt (-(1 + ((0 : ℕ) : ℤ))) J : ℤ)) : K) =
        algebraMap ℚ_[p] K (((fallInt (-(1 + ((0 : ℕ) : ℤ))) J : ℤ)) : ℚ_[p]) :=
      (map_intCast _ _).symm
    rw [this]
    exact gc_nonneg hG (Padic.norm_int_le_one _)
  have h2 : 0 ≤ w (Omega.twist (cz K z) X' (-1) (J + 1 + 0)) := by
    unfold Omega.twist cz
    rw [AddValuation.map_mul]
    have : (algebraMap ℚ_[p] K z) ^ (-1 : ℤ) = algebraMap ℚ_[p] K (z ^ (-1 : ℤ)) :=
      (map_zpow₀ _ _ _).symm
    rw [this]
    exact add_nonneg (gc_nonneg hG (by rw [norm_zpow, hz]; simp)) (hX _)
  exact add_nonneg h1 h2

/-- **[DNJ] R3, the Gauss constant of the frame-B model.**  `Ξ = Z 1 J` has `v(Ξ) ≥ J + 1`, for integral
free constants `X'`, a unit twist `z` and `J < p` (the audit's `p ≥ J + 3` gives it). -/
theorem Xi_val_ge (hG : GaussCompat p w) (v : ℤ_[p]) (hv : IsUnit (1 - v)) {z : ℚ_[p]}
    (hz : ‖z‖ = 1) {J : ℕ} (hJ : J < p) (X' : ℕ → K) (hX : ∀ s, 0 ≤ w (X' s)) :
    (((J : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ w (frameZ v hv z J X' 1 J) := by
  rw [frameZ_one]
  simp only [frameA, le_refl, ite_true, Nat.sub_self]
  rw [AddValuation.map_mul, ← map_inv₀]
  have h1 : (((J : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ w (algebraMap ℚ_[p] K (cAnch p z J 0)⁻¹) :=
    hG _ _ (le_of_eq (l4g_norm_cAnch_inv hz hJ))
  have h2 : 0 ≤ w (frameTarget z J X' 0 - Rreg v hv z J 0) :=
    AddValuation.map_le_sub w (frameTarget_nonneg hG hz J X' hX) (Rreg_nonneg hG v hv hz hJ)
  calc (((J : ℤ) + 1 : ℤ) : WithTop ℤ) = (((J : ℤ) + 1 : ℤ) : WithTop ℤ) + 0 := (add_zero _).symm
    _ ≤ _ := add_le_add h1 h2

end Gauss

section PAdic
variable (p : ℕ) [hp : Fact p.Prime] (σ : Type*)

/-- The Gauss valuation of `ℚ_p(X_σ)` is `v_p` on the integers (`PAdicVal`). -/
theorem gaussVal_padicVal : PAdicVal (gaussVal p σ) p := by
  refine ⟨fun n hn => ?_⟩
  have h1 : ((n : ℕ) : GaussK p σ) = algebraMap ℚ_[p] (GaussK p σ) (n : ℚ_[p]) :=
    (map_natCast (algebraMap ℚ_[p] (GaussK p σ)) n).symm
  rw [h1, gaussVal_algebraMap, Padic.addValuation.apply (Nat.cast_ne_zero.2 hn.ne'),
    Padic.valuation_natCast]
  norm_cast

end PAdic

end CatalanCore.Uniform.Content.Generic.UR
