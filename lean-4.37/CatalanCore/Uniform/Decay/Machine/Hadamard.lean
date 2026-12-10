module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!# DF05: the Hadamard finite part (Q-H)

`FP = lim_{ε→0⁺} (I(ε) − P(1/ε) − r log ε)`, `P` a polynomial with no constant term, `r` the log
coefficient. `P`, `r` and `FP` are unique, so the finite part is well defined.
-/
namespace CatalanCore.Uniform.Decay.Machine

open Filter Topology Polynomial

/-- `L` is the finite part of `I` with principal polynomial `P` and log coefficient `r`. -/
def HasFinitePart (I : ℝ → ℂ) (P : ℂ[X]) (r L : ℂ) : Prop :=
  P.coeff 0 = 0 ∧ Tendsto (fun ε : ℝ => I ε - P.eval ((ε⁻¹ : ℝ) : ℂ) - r * Complex.log (ε : ℂ))
    (𝓝[>] 0) (𝓝 L)

/-- The same with ramification `e ≥ 1`: the principal part is a polynomial in `ε^(-1/e)` (no constant term),
the log term as before. `e = 1` is `HasFinitePart` (`hasFinitePartE_one`). -/
def HasFinitePartE (e : ℕ) (I : ℝ → ℂ) (P : ℂ[X]) (r L : ℂ) : Prop :=
  P.coeff 0 = 0 ∧ Tendsto (fun ε : ℝ =>
    I ε - P.eval (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) - r * Complex.log (ε : ℂ)) (𝓝[>] 0) (𝓝 L)

/-- The finite part (junk `0` when there is none; callers certify existence). It is the finite part for any
ramification `e ≥ 1` of the principal part (they all agree: `hasFinitePartE_unique`). -/
noncomputable def finitePart (I : ℝ → ℂ) : ℂ :=
  Classical.epsilon fun L => ∃ (e : ℕ) (P : ℂ[X]) (r : ℂ), 0 < e ∧ HasFinitePartE e I P r L

/-- Core growth lemma: `Q(1/ε) + s log ε` converges only if `Q = 0`, `s = 0`, limit `0`. -/
theorem hadamard_core (Q : ℂ[X]) (hQ : Q.coeff 0 = 0) (s M : ℂ)
    (h : Tendsto (fun ε : ℝ => Q.eval ((ε⁻¹ : ℝ) : ℂ) + s * Complex.log (ε : ℂ))
      (𝓝[>] 0) (𝓝 M)) : Q = 0 ∧ s = 0 ∧ M = 0 := by
  have hlogε : ∀ ε : ℝ, 0 < ε → Complex.log (ε : ℂ) = ((Real.log ε : ℝ) : ℂ) := fun ε hε =>
    (Complex.ofReal_log hε.le).symm
  have hQ0 : Q = 0 := by
    by_contra hne
    have hd : 0 < Q.natDegree := by
      by_contra hd0
      have : Q = Polynomial.C (Q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hd0)
      exact hne (by rw [this, hQ]; simp)
    set d := Q.natDegree with hdd
    -- the polynomial part times ε^d
    let F : ℝ → ℂ := fun ε : ℝ => ∑ i ∈ Finset.range (d + 1), Q.coeff i * (ε : ℂ) ^ (d - i)
    have hF : Tendsto F (𝓝[>] 0) (𝓝 (Q.coeff d)) := by
      have hc : Continuous F := by fun_prop
      have h0 : F 0 = Q.coeff d := by
        simp only [F]
        rw [Finset.sum_eq_single_of_mem d (by simp)]
        · simp
        · intro i hi hid
          have : d - i ≠ 0 := by
            have := Finset.mem_range.mp hi; omega
          simp [this]
      rw [← h0]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hpoly : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), (ε : ℂ) ^ d * Q.eval ((ε⁻¹ : ℝ) : ℂ) = F ε := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hε)
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ d := by have := Finset.mem_range.mp hi; omega
      rw [pow_sub₀ _ hε0 hi']
      push_cast
      ring
    have hlogpart : Tendsto (fun ε : ℝ => (ε : ℂ) ^ d * (s * Complex.log (ε : ℂ)))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 := tendsto_log_mul_rpow_nhdsGT_zero (r := (d : ℝ)) (by exact_mod_cast hd)
      have h2 : Tendsto (fun ε : ℝ => s * (((Real.log ε * ε ^ (d : ℝ) : ℝ)) : ℂ))
          (𝓝[>] 0) (𝓝 (s * ((0 : ℝ) : ℂ))) :=
        ((Complex.continuous_ofReal.tendsto 0).comp h1).const_mul s
      simp only [Complex.ofReal_zero, mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [hlogε ε hε, Real.rpow_natCast]
      push_cast
      ring
    have hA : Tendsto (fun ε : ℝ => (ε : ℂ) ^ d * (Q.eval ((ε⁻¹ : ℝ) : ℂ) +
        s * Complex.log (ε : ℂ))) (𝓝[>] 0) (𝓝 (Q.coeff d + 0)) := by
      have := hF.add hlogpart
      refine this.congr' ?_
      filter_upwards [hpoly] with ε he
      rw [mul_add, he]
    have hB : Tendsto (fun ε : ℝ => (ε : ℂ) ^ d * (Q.eval ((ε⁻¹ : ℝ) : ℂ) +
        s * Complex.log (ε : ℂ))) (𝓝[>] 0) (𝓝 (0 * M)) := by
      have hp : Tendsto (fun ε : ℝ => (ε : ℂ) ^ d) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun ε : ℝ => (ε : ℂ) ^ d := by fun_prop
        have h0 := this.continuousAt (x := 0) |>.tendsto
        simp only [Complex.ofReal_zero] at h0
        rw [zero_pow (Nat.pos_iff_ne_zero.mp hd)] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      exact hp.mul h
    have := tendsto_nhds_unique hA hB
    simp only [add_zero, zero_mul] at this
    exact hne (Polynomial.leadingCoeff_eq_zero.mp this)
  subst hQ0
  simp only [Polynomial.eval_zero, zero_add] at h
  have hs : s = 0 := by
    by_contra hs
    have h1 : Tendsto (fun ε : ℝ => ‖s * Complex.log (ε : ℂ)‖) (𝓝[>] 0) atTop := by
      have hl := Real.tendsto_log_nhdsGT_zero
      have hn : Tendsto (fun ε : ℝ => |Real.log ε|) (𝓝[>] 0) atTop :=
        tendsto_abs_atBot_atTop.comp hl
      have := hn.const_mul_atTop (norm_pos_iff.mpr hs)
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [norm_mul, hlogε ε hε, Complex.norm_real, Real.norm_eq_abs]
    exact not_tendsto_atTop_of_tendsto_nhds h.norm h1
  subst hs
  simp only [zero_mul] at h
  exact ⟨rfl, rfl, (tendsto_nhds_unique h tendsto_const_nhds)⟩

theorem hasFinitePart_unique {I : ℝ → ℂ} {P P' : ℂ[X]} {r r' L L' : ℂ}
    (h : HasFinitePart I P r L) (h' : HasFinitePart I P' r' L') :
    P = P' ∧ r = r' ∧ L = L' := by
  have hd := h'.2.sub h.2
  have e : (fun ε : ℝ => (I ε - P'.eval ((ε⁻¹ : ℝ) : ℂ) - r' * Complex.log (ε : ℂ)) -
      (I ε - P.eval ((ε⁻¹ : ℝ) : ℂ) - r * Complex.log (ε : ℂ))) =
      fun ε : ℝ => (P - P').eval ((ε⁻¹ : ℝ) : ℂ) + (r - r') * Complex.log (ε : ℂ) := by
    funext ε; simp [Polynomial.eval_sub]; ring
  rw [e] at hd
  have hc := hadamard_core (P - P') (by simp [h.1, h'.1]) (r - r') (L' - L) hd
  refine ⟨sub_eq_zero.mp hc.1, sub_eq_zero.mp hc.2.1, ?_⟩
  exact (sub_eq_zero.mp hc.2.2).symm

theorem hasFinitePartE_one {I : ℝ → ℂ} {P : ℂ[X]} {r L : ℂ} :
    HasFinitePartE 1 I P r L ↔ HasFinitePart I P r L := by
  simp [HasFinitePartE, HasFinitePart]

private theorem tendsto_pow_nhdsGT {m : ℕ} (hm : 0 < m) :
    Tendsto (fun δ : ℝ => δ ^ m) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : Tendsto (fun δ : ℝ => δ ^ m) (𝓝 0) (𝓝 ((0 : ℝ) ^ m)) :=
      (continuous_pow m).tendsto 0
    rw [zero_pow hm.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with δ hδ using pow_pos hδ m

/-- Substituting `ε = η^m` multiplies the ramification: `P(1/η)` becomes `P(1/η^m)`-free form
`expand m P`, and the log coefficient is multiplied by `m`. -/
theorem HasFinitePart.pow_comp {J : ℝ → ℂ} {P : ℂ[X]} {r L : ℂ} (h : HasFinitePart J P r L)
    {m : ℕ} (hm : 0 < m) :
    HasFinitePart (fun η => J (η ^ m)) (Polynomial.expand ℂ m P) ((m : ℂ) * r) L := by
  refine ⟨by simpa [Polynomial.coeff_expand hm] using h.1, ?_⟩
  have := h.2.comp (tendsto_pow_nhdsGT hm)
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη' : 0 < η := hη
  simp only [Function.comp]
  rw [Polynomial.expand_eval]
  have e1 : ((η ^ m : ℝ)⁻¹ : ℝ) = ((η⁻¹ : ℝ)) ^ m := by rw [inv_pow]
  have e2 : Complex.log (((η ^ m : ℝ)) : ℂ) = (m : ℂ) * Complex.log (η : ℂ) := by
    rw [← Complex.ofReal_log (pow_pos hη' m).le, ← Complex.ofReal_log hη'.le,
      Real.log_pow]; push_cast; ring
  rw [e1, e2]; push_cast; ring

/-- `e`-ramified finite part = ordinary finite part in `δ = ε^(1/e)`. -/
theorem HasFinitePartE.toPart {e : ℕ} (he : 0 < e) {I : ℝ → ℂ} {P : ℂ[X]} {r L : ℂ}
    (h : HasFinitePartE e I P r L) : HasFinitePart (fun δ => I (δ ^ e)) P ((e : ℂ) * r) L := by
  refine ⟨h.1, ?_⟩
  have := h.2.comp (tendsto_pow_nhdsGT he)
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  simp only [Function.comp]
  have e1 : ((δ ^ e) ^ ((e : ℝ)⁻¹) : ℝ) = δ := Real.pow_rpow_inv_natCast hδ'.le he.ne'
  have e2 : Complex.log (((δ ^ e : ℝ)) : ℂ) = (e : ℂ) * Complex.log (δ : ℂ) := by
    rw [← Complex.ofReal_log (pow_pos hδ' e).le, ← Complex.ofReal_log hδ'.le,
      Real.log_pow]; push_cast; ring
  rw [e1, e2]; push_cast; ring

/-- The finite part is independent of the ramification used to describe the principal part. -/
theorem hasFinitePartE_unique {e e' : ℕ} (he : 0 < e) (he' : 0 < e') {I : ℝ → ℂ} {P P' : ℂ[X]}
    {r r' L L' : ℂ} (h : HasFinitePartE e I P r L) (h' : HasFinitePartE e' I P' r' L') :
    r = r' ∧ L = L' := by
  have a := (h.toPart he).pow_comp he'
  have b := (h'.toPart he').pow_comp he
  have ef : (fun η : ℝ => (fun δ : ℝ => I (δ ^ e)) (η ^ e')) =
      (fun η : ℝ => (fun δ : ℝ => I (δ ^ e')) (η ^ e)) := by
    funext η; simp only [← pow_mul, mul_comm e e']
  rw [ef] at a
  obtain ⟨-, hr, hL⟩ := hasFinitePart_unique a b
  refine ⟨?_, hL⟩
  have hne : ((e : ℂ) * e') ≠ 0 := by exact_mod_cast (Nat.mul_pos he he').ne'
  have : (e' : ℂ) * ((e : ℂ) * r) = (e : ℂ) * ((e' : ℂ) * r') := hr
  have h2 : ((e : ℂ) * e') * r = ((e : ℂ) * e') * r' := by linear_combination this
  exact mul_left_cancel₀ hne h2

theorem finitePart_eqE {e : ℕ} (he : 0 < e) {I : ℝ → ℂ} {P : ℂ[X]} {r L : ℂ}
    (h : HasFinitePartE e I P r L) : finitePart I = L := by
  have hex : ∃ L, ∃ (e : ℕ) (P : ℂ[X]) (r : ℂ), 0 < e ∧ HasFinitePartE e I P r L := ⟨L, e, P, r, he, h⟩
  obtain ⟨e', P', r', he', h'⟩ := Classical.epsilon_spec hex
  exact (hasFinitePartE_unique he he' h h').2.symm

theorem finitePart_eq {I : ℝ → ℂ} {P : ℂ[X]} {r L : ℂ} (h : HasFinitePart I P r L) :
    finitePart I = L :=
  finitePart_eqE one_pos (hasFinitePartE_one.mpr h)

end CatalanCore.Uniform.Decay.Machine
