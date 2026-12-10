module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.FieldTheory.Laurent
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import CatalanCore.Uniform.Content.Generic.TheoremD.Rat
public import CatalanCore.Uniform.Content.Generic.TheoremD.Identity

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.TheoremD.Existence

open Finset Filter Topology PadicInt

variable {p : ℕ} [hp : Fact p.Prime]

lemma isUnit_iff_toZMod (x : ℤ_[p]) : IsUnit x ↔ toZMod x ≠ 0 := by
  have : toZMod x = 0 ↔ x ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← RingHom.mem_ker, ker_toZMod]
  rw [ne_eq, this, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

lemma isUnit_one_sub_pow (v : ℤ_[p]) (hv : IsUnit (1 - v)) (N : ℕ) :
    IsUnit (1 - v ^ (p ^ N)) := by
  rw [isUnit_iff_toZMod] at hv ⊢
  have h1 : toZMod (v ^ (p ^ N)) = toZMod v := by
    rw [map_pow]; exact ZMod.pow_card_pow _
  simpa [h1] using hv

lemma norm_one_sub_pow (v : ℤ_[p]) (hv : IsUnit (1 - v)) (N : ℕ) :
    ‖(1 - (v : ℚ_[p]) ^ (p ^ N))‖ = 1 := by
  have h := (PadicInt.isUnit_iff).1 (isUnit_one_sub_pow v hv N)
  rw [PadicInt.norm_def] at h
  simpa using h

/-- `Σ_{k < M} v^k f(k)`. -/
noncomputable def tSum (v : ℚ_[p]) (M : ℕ) (f : ℤ_[p] → ℚ_[p]) : ℚ_[p] :=
  ∑ k ∈ range M, v ^ k * f (k : ℤ_[p])

/-- the approximation `(1 - v^{p^N})^{-1} Σ_{k < p^N} v^k f(k)` of the twisted measure. -/
noncomputable def tApprox (v : ℚ_[p]) (N : ℕ) (f : ℤ_[p] → ℚ_[p]) : ℚ_[p] :=
  (1 - v ^ (p ^ N))⁻¹ * tSum v (p ^ N) f

lemma tSum_block (v : ℚ_[p]) (M : ℕ) (f : ℤ_[p] → ℚ_[p]) (j : ℕ) :
    tSum v (M * j) f = ∑ j' ∈ range j, (v ^ M) ^ j' *
      tSum v M (fun x => f (x + ((M * j' : ℕ) : ℤ_[p]))) := by
  induction j with
  | zero => simp [tSum]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih, mul_add, mul_one]
    unfold tSum
    rw [Finset.sum_range_add, mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [pow_add, pow_mul]
    push_cast
    rw [add_comm (x : ℤ_[p])]
    ring

lemma norm_tSum_le (v : ℤ_[p]) (M : ℕ) (f : ℤ_[p] → ℚ_[p]) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ C) : ‖tSum (v : ℚ_[p]) M f‖ ≤ C := by
  unfold tSum
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC (fun k _ => ?_)
  rw [norm_mul, norm_pow]
  have hv : ‖(v : ℚ_[p])‖ ≤ 1 := by
    have := v.norm_le_one
    rwa [PadicInt.norm_def] at this
  calc ‖(v : ℚ_[p])‖ ^ k * ‖f k‖ ≤ 1 * C := by
        apply mul_le_mul (pow_le_one₀ (norm_nonneg _) hv) (hf _) (norm_nonneg _) zero_le_one
    _ = C := one_mul C


lemma norm_nat_mul_le (N m : ℕ) : ‖((p ^ N * m : ℕ) : ℤ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ N := by
  push_cast
  rw [norm_mul, norm_pow, PadicInt.norm_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

lemma norm_pow_le_one (v : ℤ_[p]) (j : ℕ) : ‖(v : ℚ_[p]) ^ j‖ ≤ 1 := by
  rw [norm_pow]
  have := v.norm_le_one
  rw [PadicInt.norm_def] at this
  exact pow_le_one₀ (norm_nonneg _) this

lemma tApprox_succ_sub (v : ℤ_[p]) (hv : IsUnit (1 - v)) (N : ℕ) (f : ℤ_[p] → ℚ_[p]) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hω : ∀ x y : ℤ_[p], ‖x - y‖ ≤ ((p : ℝ)⁻¹) ^ N → ‖f x - f y‖ ≤ ε) :
    ‖tApprox (v : ℚ_[p]) (N + 1) f - tApprox (v : ℚ_[p]) N f‖ ≤ ε := by
  set w : ℚ_[p] := (v : ℚ_[p]) ^ (p ^ N) with hw
  have h1 : ‖1 - w‖ = 1 := norm_one_sub_pow v hv N
  have h2 : ‖1 - w ^ p‖ = 1 := by
    have := norm_one_sub_pow v hv (N + 1)
    rwa [pow_succ, pow_mul] at this
  have hw1 : 1 - w ≠ 0 := by intro h; rw [h] at h1; simp at h1
  have hw2 : 1 - w ^ p ≠ 0 := by intro h; rw [h] at h2; simp at h2
  have hgeom : (∑ j ∈ range p, w ^ j) * (1 - w) = 1 - w ^ p := geom_sum_mul_neg w p
  have hS : (∑ j ∈ range p, w ^ j) ≠ 0 := by
    intro h; rw [h, zero_mul] at hgeom; exact hw2 hgeom.symm
  set A := tSum (v : ℚ_[p]) (p ^ N) f with hA
  set E := ∑ j ∈ range p, w ^ j * (tSum (v : ℚ_[p]) (p ^ N)
      (fun x => f (x + ((p ^ N * j : ℕ) : ℤ_[p]))) - A) with hE
  have hEb : ‖E‖ ≤ ε := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε (fun j _ => ?_)
    rw [norm_mul]
    have hwn : ‖w ^ j‖ ≤ 1 := by
      rw [hw, ← pow_mul]; exact norm_pow_le_one v _
    have hd : ‖tSum (v : ℚ_[p]) (p ^ N) (fun x => f (x + ((p ^ N * j : ℕ) : ℤ_[p]))) - A‖ ≤ ε := by
      have : tSum (v : ℚ_[p]) (p ^ N) (fun x => f (x + ((p ^ N * j : ℕ) : ℤ_[p]))) - A =
          tSum (v : ℚ_[p]) (p ^ N) (fun x => f (x + ((p ^ N * j : ℕ) : ℤ_[p])) - f x) := by
        unfold tSum
        rw [hA, tSum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring
      rw [this]
      exact norm_tSum_le v _ _ ε hε (fun x => hω _ _ (by
        simpa using norm_nat_mul_le (p := p) N j))
    calc ‖w ^ j‖ * _ ≤ 1 * ε := mul_le_mul hwn hd (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε
  have hb : tSum (v : ℚ_[p]) (p ^ (N + 1)) f =
      (∑ j ∈ range p, w ^ j) * A + E := by
    rw [pow_succ, tSum_block, hE]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← hw]; ring
  have hkey : tApprox (v : ℚ_[p]) (N + 1) f - tApprox (v : ℚ_[p]) N f = (1 - w ^ p)⁻¹ * E := by
    unfold tApprox
    rw [hb, show ((v : ℚ_[p]) ^ (p ^ (N + 1))) = w ^ p by rw [hw, ← pow_mul, ← pow_succ]]
    rw [← hw, ← hA]
    have hinv : (1 - w)⁻¹ = (1 - w ^ p)⁻¹ * ∑ j ∈ range p, w ^ j := by
      rw [← hgeom]; field_simp
    rw [hinv]; ring
  rw [hkey, norm_mul, norm_inv, h2, inv_one, one_mul]
  exact hEb

lemma tApprox_tendsto (v : ℤ_[p]) (hv : IsUnit (1 - v)) (f : C(ℤ_[p], ℚ_[p])) :
    ∃ L, Tendsto (fun N => tApprox (v : ℚ_[p]) N f) atTop (𝓝 L) := by
  set d : ℕ → ℚ_[p] := fun N => tApprox (v : ℚ_[p]) (N + 1) f - tApprox (v : ℚ_[p]) N f with hd
  have hd0 : Tendsto d atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    have huc := CompactSpace.uniformContinuous_of_continuous f.continuous
    obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (by linarith)
    have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one hδ hp1
    refine ⟨N0, fun N hN => ?_⟩
    have hle : ((p : ℝ)⁻¹) ^ N ≤ ((p : ℝ)⁻¹) ^ N0 :=
      pow_le_pow_of_le_one (by positivity) hp1.le hN
    have := tApprox_succ_sub v hv N f (ε / 2) (by linarith) (fun x y hxy => by
      have h3 : dist x y < δ := by
        rw [dist_eq_norm]; exact lt_of_le_of_lt hxy (lt_of_le_of_lt hle hN0)
      have := hδf h3
      rw [dist_eq_norm] at this
      exact this.le)
    simp only [dist_zero_right, norm_norm]
    calc ‖d N‖ ≤ ε / 2 := this
      _ < ε := by linarith
  have hsum : Summable d := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]; exact hd0
  refine ⟨tApprox (v : ℚ_[p]) 0 f + ∑' n, d n, ?_⟩
  have h1 := hsum.hasSum.tendsto_sum_nat
  have h2 := h1.const_add (tApprox (v : ℚ_[p]) 0 f)
  refine h2.congr (fun N => ?_)
  rw [hd, Finset.sum_range_sub (fun N => tApprox (v : ℚ_[p]) N f)]
  ring


/-- the twisted measure `μ_v(f) = lim_N (1 - v^{p^N})^{-1} Σ_{k<p^N} v^k f(k)` on continuous
functions `ℤ_p → ℚ_p` (`Σ_{k ≥ 0} v^k f(k)` regularised, `1 - v` a unit). -/
noncomputable def twMu (v : ℤ_[p]) (hv : IsUnit (1 - v)) (f : C(ℤ_[p], ℚ_[p])) : ℚ_[p] :=
  Classical.choose (tApprox_tendsto v hv f)

lemma twMu_spec (v : ℤ_[p]) (hv : IsUnit (1 - v)) (f : C(ℤ_[p], ℚ_[p])) :
    Tendsto (fun N => tApprox (v : ℚ_[p]) N f) atTop (𝓝 (twMu v hv f)) :=
  Classical.choose_spec (tApprox_tendsto v hv f)

lemma tApprox_add (v : ℚ_[p]) (N : ℕ) (f g : ℤ_[p] → ℚ_[p]) :
    tApprox v N (fun x => f x + g x) = tApprox v N f + tApprox v N g := by
  unfold tApprox tSum
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma tApprox_smul (v : ℚ_[p]) (N : ℕ) (c : ℚ_[p]) (f : ℤ_[p] → ℚ_[p]) :
    tApprox v N (fun x => c * f x) = c * tApprox v N f := by
  unfold tApprox tSum
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- `μ_v` is `ℚ_p`-linear. -/
noncomputable def twMuL (v : ℤ_[p]) (hv : IsUnit (1 - v)) : C(ℤ_[p], ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p] where
  toFun := twMu v hv
  map_add' f g := by
    refine tendsto_nhds_unique (twMu_spec v hv (f + g)) ?_
    have := (twMu_spec v hv f).add (twMu_spec v hv g)
    refine this.congr (fun N => ?_)
    exact (tApprox_add (v : ℚ_[p]) N f g).symm
  map_smul' c f := by
    refine tendsto_nhds_unique (twMu_spec v hv (c • f)) ?_
    have := (twMu_spec v hv f).const_mul c
    refine this.congr (fun N => ?_)
    exact (tApprox_smul (v : ℚ_[p]) N c f).symm

/-- norm `≤ 1`: `|μ_v f| ≤ sup |f|`. -/
lemma twMu_norm_le (v : ℤ_[p]) (hv : IsUnit (1 - v)) (f : C(ℤ_[p], ℚ_[p])) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ C) : ‖twMu v hv f‖ ≤ C := by
  refine le_of_tendsto (tendsto_norm.comp (twMu_spec v hv f)) (Eventually.of_forall (fun N => ?_))
  simp only [Function.comp, tApprox, norm_mul, norm_inv, norm_one_sub_pow v hv N, inv_one, one_mul]
  exact norm_tSum_le v _ _ C hC hf

lemma tSum_contig (v : ℚ_[p]) (M : ℕ) (f : ℤ_[p] → ℚ_[p]) :
    tSum v M (fun x => f (x - 1) - v * f x) = f (-1) - v ^ M * f ((M : ℤ_[p]) - 1) := by
  induction M with
  | zero => simp [tSum]
  | succ M ih =>
    unfold tSum at ih ⊢
    rw [Finset.sum_range_succ, ih]
    have e : ((M : ℤ_[p]) + 1 - 1) = M := by ring
    push_cast
    rw [e]
    simp only [pow_succ]
    ring_nf

lemma tendsto_natCast_pow_zero : Tendsto (fun N : ℕ => ((p ^ N : ℕ) : ℤ_[p])) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp1).congr (fun N => ?_)
  push_cast
  rw [norm_pow, PadicInt.norm_p]

/-- **Contiguity** of the twisted measure: `μ_v(f(· - 1) - v f) = f(-1)`. -/
theorem twMu_contig (v : ℤ_[p]) (hv : IsUnit (1 - v)) (f g : C(ℤ_[p], ℚ_[p]))
    (hg : ∀ x, g x = f (x - 1) - (v : ℚ_[p]) * f x) : twMu v hv g = f (-1) := by
  refine tendsto_nhds_unique (twMu_spec v hv g) ?_
  have hlim : Tendsto (fun N : ℕ => f (((p ^ N : ℕ) : ℤ_[p]) - 1)) atTop (𝓝 (f (-1))) := by
    have h1 : Tendsto (fun N : ℕ => ((p ^ N : ℕ) : ℤ_[p]) - 1) atTop (𝓝 (0 - 1)) :=
      tendsto_natCast_pow_zero.sub_const 1
    have := (f.continuous.tendsto (0 - 1 : ℤ_[p])).comp h1
    simpa [Function.comp_def] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun N : ℕ => ‖f (-1) - f (((p ^ N : ℕ) : ℤ_[p]) - 1)‖) atTop (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hlim)
    refine this.congr (fun N => ?_)
    rw [norm_sub_rev]
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hz
  have hg' : tSum (v : ℚ_[p]) (p ^ N) g = tSum (v : ℚ_[p]) (p ^ N) (fun x => f (x - 1) - (v : ℚ_[p]) * f x) := by
    unfold tSum
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hg]
  have key : tApprox (v : ℚ_[p]) N g - f (-1) =
      (1 - (v : ℚ_[p]) ^ (p ^ N))⁻¹ * ((v : ℚ_[p]) ^ (p ^ N)) *
        (f (-1) - f (((p ^ N : ℕ) : ℤ_[p]) - 1)) := by
    have hne : (1 - (v : ℚ_[p]) ^ (p ^ N)) ≠ 0 := by
      intro h; have := norm_one_sub_pow v hv N; rw [h] at this; simp at this
    unfold tApprox
    rw [hg', tSum_contig]
    field_simp
    ring
  rw [key, norm_mul, norm_mul, norm_inv, norm_one_sub_pow v hv N, inv_one, one_mul]
  calc ‖(v : ℚ_[p]) ^ (p ^ N)‖ * ‖f (-1) - f (((p ^ N : ℕ) : ℤ_[p]) - 1)‖
      ≤ 1 * ‖f (-1) - f (((p ^ N : ℕ) : ℤ_[p]) - 1)‖ :=
        mul_le_mul_of_nonneg_right (by simpa [norm_pow] using norm_pow_le_one v (p ^ N)) (norm_nonneg _)
    _ = _ := one_mul _


/-! ### Rational functions without poles on `ℤ_p` -/

section Reg
open RatFunc Polynomial

lemma eval_div_of_ne (P Q : ℚ_[p][X]) (a : ℚ_[p]) (hQ : Q.eval a ≠ 0) :
    RatFunc.eval (RingHom.id ℚ_[p]) a (algebraMap _ (RatFunc ℚ_[p]) P / algebraMap _ _ Q) =
      P.eval a / Q.eval a := by
  have hQ0 : Q ≠ 0 := fun h => hQ (by simp [h])
  set f := (algebraMap _ (RatFunc ℚ_[p]) P / algebraMap _ _ Q : RatFunc ℚ_[p]) with hf
  have hd : Polynomial.eval₂ (RingHom.id ℚ_[p]) a (denom f) ≠ 0 := by
    intro h
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (RingHom.id ℚ_[p]) a
      (denom_div_dvd P Q) h
    simp at this
    exact hQ this
  have hQ' : Polynomial.eval₂ (RingHom.id ℚ_[p]) a (denom (algebraMap _ (RatFunc ℚ_[p]) Q)) ≠ 0 := by
    simp [denom_algebraMap]
  have hmul : f * algebraMap _ (RatFunc ℚ_[p]) Q = algebraMap _ _ P := by
    rw [hf, div_mul_cancel₀]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℚ_[p][X] (RatFunc ℚ_[p]))).2 hQ0
  have := congrArg (RatFunc.eval (RingHom.id ℚ_[p]) a) hmul
  rw [RatFunc.eval_mul _ _ hd hQ', RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at this
  rw [eq_div_iff hQ]
  simpa using this

lemma eval_eq (a : ℚ_[p]) (f : RatFunc ℚ_[p]) :
    RatFunc.eval (RingHom.id ℚ_[p]) a f = (num f).eval a / (denom f).eval a := by
  simp [RatFunc.eval, Polynomial.eval₂_id]

end Reg


section Reg2
open RatFunc Polynomial

/-- the denominator of `f` has no zero in `ℤ_p`. -/
def DenOK (f : RatFunc ℚ_[p]) : Prop := ∀ x : ℤ_[p], (denom f).eval (x : ℚ_[p]) ≠ 0

/-- rational functions with no pole on `ℤ_p`: the regular part of the domain of `Λ'`. -/
noncomputable def RegZ (p : ℕ) [Fact p.Prime] : Subalgebra ℚ_[p] (RatFunc ℚ_[p]) where
  carrier := {f | DenOK f}
  mul_mem' := by
    intro a b ha hb x h
    have h2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (denom_mul_dvd a b) h
    rw [Polynomial.eval_mul] at h2
    exact (mul_eq_zero.1 h2).elim (ha x) (hb x)
  add_mem' := by
    intro a b ha hb x h
    have h2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (denom_add_dvd a b) h
    rw [Polynomial.eval_mul] at h2
    exact (mul_eq_zero.1 h2).elim (ha x) (hb x)
  one_mem' := by intro x; simp [denom_one]
  zero_mem' := by intro x; simp
  algebraMap_mem' := by intro c x; simp [RatFunc.algebraMap_eq_C, denom_C]

lemma DenOK.eval₂ {f : RatFunc ℚ_[p]} (hf : DenOK f) (x : ℤ_[p]) :
    Polynomial.eval₂ (RingHom.id ℚ_[p]) (x : ℚ_[p]) (denom f) ≠ 0 := by
  simpa [Polynomial.eval₂_id] using hf x

lemma eval_laurent (r a : ℚ_[p]) (f : RatFunc ℚ_[p]) (hf : (denom f).eval (a + r) ≠ 0) :
    RatFunc.eval (RingHom.id ℚ_[p]) a (laurent r f) = RatFunc.eval (RingHom.id ℚ_[p]) (a + r) f := by
  conv_lhs => rw [← RatFunc.num_div_denom f, laurent_div]
  have h1 : (taylor r (denom f)).eval a ≠ 0 := by rw [Polynomial.taylor_eval]; exact hf
  rw [eval_div_of_ne _ _ _ h1, eval_eq (a + r) f, Polynomial.taylor_eval, Polynomial.taylor_eval]

lemma DenOK.laurent_neg {f : RatFunc ℚ_[p]} (hf : DenOK f) : DenOK (laurent (-1) f) := by
  intro x h
  have hrep : laurent (-1) f = algebraMap _ (RatFunc ℚ_[p]) (taylor (-1) (num f)) /
      algebraMap _ _ (taylor (-1) (denom f)) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, laurent_div]
  have hdvd : denom (laurent (-1) f) ∣ taylor (-1) (denom f) := by
    have := denom_div_dvd (taylor (-1) (num f)) (taylor (-1) (denom f))
    rwa [← hrep] at this
  have hd := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h
  rw [Polynomial.taylor_eval] at hd
  apply hf (x - 1)
  rw [← hd]; congr 1; push_cast; ring

lemma eval_smul' (a c : ℚ_[p]) (f : RatFunc ℚ_[p]) (hf : (denom f).eval a ≠ 0) :
    RatFunc.eval (RingHom.id ℚ_[p]) a (c • f) = c * RatFunc.eval (RingHom.id ℚ_[p]) a f := by
  rw [RatFunc.smul_eq_C_mul, RatFunc.eval_mul _ _ (by simp [denom_C]) (by simpa [Polynomial.eval₂_id] using hf)]
  simp

lemma RegZ.ok (f : RegZ p) : DenOK f.1 := f.2

/-- the continuous function `x ↦ f(x)` on `ℤ_p`. -/
noncomputable def regFun (f : RatFunc ℚ_[p]) (hf : DenOK f) : C(ℤ_[p], ℚ_[p]) where
  toFun x := (num f).eval (x : ℚ_[p]) / (denom f).eval (x : ℚ_[p])
  continuous_toFun := by
    refine Continuous.div ?_ ?_ (fun x => hf x)
    · exact (Polynomial.continuous _).comp continuous_subtypeVal
    · exact (Polynomial.continuous _).comp continuous_subtypeVal

lemma regFun_apply (f : RatFunc ℚ_[p]) (hf : DenOK f) (x : ℤ_[p]) :
    regFun f hf x = RatFunc.eval (RingHom.id ℚ_[p]) (x : ℚ_[p]) f := by
  rw [eval_eq]; rfl

lemma regFun_add (f g : RatFunc ℚ_[p]) (hf : DenOK f) (hg : DenOK g) (hfg : DenOK (f + g)) (x : ℤ_[p]) :
    regFun (f + g) hfg x = regFun f hf x + regFun g hg x := by
  simp only [regFun_apply]
  exact RatFunc.eval_add _ _ (hf.eval₂ x) (hg.eval₂ x)

lemma regFun_mul (f g : RatFunc ℚ_[p]) (hf : DenOK f) (hg : DenOK g) (hfg : DenOK (f * g)) (x : ℤ_[p]) :
    regFun (f * g) hfg x = regFun f hf x * regFun g hg x := by
  simp only [regFun_apply]
  exact RatFunc.eval_mul _ _ (hf.eval₂ x) (hg.eval₂ x)

/-- `f ↦ (x ↦ f(x))`, `ℚ_p`-linear on `RegZ`. -/
noncomputable def regFunL : RegZ p →ₗ[ℚ_[p]] C(ℤ_[p], ℚ_[p]) where
  toFun f := regFun f.1 f.2
  map_add' f g := by
    ext x
    exact regFun_add f.1 g.1 f.2 g.2 (add_mem f.2 g.2 : f.1 + g.1 ∈ RegZ p) x
  map_smul' c f := by
    ext x
    simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
    exact eval_smul' _ _ _ (f.2 x)

/-- **The level-1 contiguity functional on rational functions without pole on `ℤ_p`**
(Proposition E(I), `r = 0`): `Λ'(f) = μ_v(x ↦ f(x))`. -/
noncomputable def muReg (v : ℤ_[p]) (hv : IsUnit (1 - v)) : RegZ p →ₗ[ℚ_[p]] ℚ_[p] :=
  (twMuL v hv).comp regFunL

lemma muReg_norm_le (v : ℤ_[p]) (hv : IsUnit (1 - v)) (f : RegZ p) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ x : ℤ_[p], ‖RatFunc.eval (RingHom.id ℚ_[p]) (x : ℚ_[p]) f.1‖ ≤ C) :
    ‖muReg v hv f‖ ≤ C :=
  twMu_norm_le v hv _ C hC (fun x => by
    have := hf x
    rwa [← regFun_apply f.1 f.2 x] at this)

/-- **Contiguity**: `Λ'(h(y - 1) - v h(y)) = h(-1)` for `h` without pole on `ℤ_p`
(`T'h = h(y-1) - v h(y)` is written `laurent (-1) h + C(-v) * h`). -/
theorem muReg_contig (v : ℤ_[p]) (hv : IsUnit (1 - v)) (h : RegZ p)
    (h' : RegZ p) (hh' : h'.1 = laurent (-1) h.1 + RatFunc.C (-(v : ℚ_[p])) * h.1) :
    muReg v hv h' = RatFunc.eval (RingHom.id ℚ_[p]) (-1) h.1 := by
  have key := twMu_contig v hv (regFun h.1 (RegZ.ok h)) (regFun h'.1 (RegZ.ok h')) (fun x => by
    simp only [regFun_apply]
    rw [hh']
    have hs : DenOK (laurent (-1) h.1) := h.2.laurent_neg
    have hc : DenOK (RatFunc.C (-(v : ℚ_[p])) * h.1) := by
      refine (RegZ p).mul_mem ?_ h.2
      rw [← RatFunc.algebraMap_eq_C]; exact (RegZ p).algebraMap_mem _
    have hx1 : (denom h.1).eval ((x : ℚ_[p]) + -1) ≠ 0 := by
      have := h.2 (x - 1)
      push_cast at this
      simpa [sub_eq_add_neg] using this
    have hC : Polynomial.eval₂ (RingHom.id ℚ_[p]) (x : ℚ_[p]) (denom (RatFunc.C (-(v : ℚ_[p])))) ≠ 0 := by
      rw [denom_C]; simp
    rw [RatFunc.eval_add _ _ (hs.eval₂ x) (hc.eval₂ x), RatFunc.eval_mul _ _ hC (h.2.eval₂ x),
      RatFunc.eval_C, eval_laurent _ _ _ hx1]
    push_cast
    simp [sub_eq_add_neg])
  have e : muReg v hv h' = twMu v hv (regFun h'.1 (RegZ.ok h')) := rfl
  rw [e, key, regFun_apply]
  simp

end Reg2


/-! ### The polynomial values `ℰ_d(v) = Λ'(y^d)` -/

section Euler

/-- the continuous function `x ↦ (x + c)^d` on `ℤ_p`. -/
noncomputable def pwc (c : ℚ_[p]) (d : ℕ) : C(ℤ_[p], ℚ_[p]) where
  toFun x := ((x : ℚ_[p]) + c) ^ d
  continuous_toFun := by fun_prop

/-- `ℰ_d(v) = Λ'(y^d)`: the Eulerian value `Σ_{k ≥ 0} v^k k^d` (rational continuation),
defined as the twisted measure of `x ↦ x^d`. -/
noncomputable def eulerE (v : ℤ_[p]) (hv : IsUnit (1 - v)) (d : ℕ) : ℚ_[p] :=
  twMu v hv (pwc 0 d)

lemma eulerE_norm_le (v : ℤ_[p]) (hv : IsUnit (1 - v)) (d : ℕ) : ‖eulerE v hv d‖ ≤ 1 := by
  refine twMu_norm_le v hv _ 1 zero_le_one (fun x => ?_)
  simp only [pwc, ContinuousMap.coe_mk, add_zero, norm_pow]
  have := x.norm_le_one
  rw [PadicInt.norm_def] at this
  exact pow_le_one₀ (norm_nonneg _) this

lemma pwc_one_eq_sum (d : ℕ) :
    (pwc (1 : ℚ_[p]) d : C(ℤ_[p], ℚ_[p])) =
      ∑ i ∈ range (d + 1), ((d.choose i : ℕ) : ℚ_[p]) • (pwc 0 i : C(ℤ_[p], ℚ_[p])) := by
  ext x
  simp only [pwc, ContinuousMap.coe_mk, add_zero, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  rw [add_pow]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [mul_comm]

/-- the recursion of `eulerMom` (`UR/InfForm`, spec 9.4): `(1 - v) ℰ_d = [d = 0] + v Σ_{i<d} C(d,i) ℰ_i`;
it determines `ℰ_d` and shows `μ_v(y^d) = Σ_{k ≥ 0} v^k k^d` regularised. -/
theorem eulerE_rec (v : ℤ_[p]) (hv : IsUnit (1 - v)) (d : ℕ) :
    (1 - (v : ℚ_[p])) * eulerE v hv d =
      (if d = 0 then 1 else 0) + (v : ℚ_[p]) * ∑ i ∈ range d, (d.choose i : ℚ_[p]) * eulerE v hv i := by
  set f : C(ℤ_[p], ℚ_[p]) := pwc 1 d with hf
  set g : C(ℤ_[p], ℚ_[p]) := pwc 0 d - (v : ℚ_[p]) • f with hg
  have key := twMu_contig v hv f g (fun x => by
    simp [hg, hf, pwc])
  have e1 : twMu v hv g = eulerE v hv d - (v : ℚ_[p]) * twMu v hv f := by
    have := (twMuL v hv).map_sub (pwc 0 d) ((v : ℚ_[p]) • f)
    have h2 := (twMuL v hv).map_smul (v : ℚ_[p]) f
    simp only [twMuL, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at this h2
    rw [hg, this, h2]; rfl
  have e2 : twMu v hv f = ∑ i ∈ range (d + 1), (d.choose i : ℚ_[p]) * eulerE v hv i := by
    have := congrArg (twMuL v hv) (pwc_one_eq_sum (p := p) d)
    rw [map_sum] at this
    simp only [map_smul, twMuL, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at this
    exact this
  rw [e1, e2, Finset.sum_range_succ] at key
  have h0 : f (-1) = if d = 0 then 1 else 0 := by
    simp [hf, pwc]
    split_ifs <;> simp_all
  rw [h0] at key
  simp only [Nat.choose_self, Nat.cast_one, one_mul] at key
  linear_combination key

end Euler

end CatalanCore.Uniform.Content.Generic.TheoremD.Existence
