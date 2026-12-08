module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXRows

@[expose] public section

/-!# DF05 fp-x rows 2 (g3, 6 Dec): weights and the by-parts finite part (the differentials `z^k F' dz`, `F dz`)

Curve-free. `CircleFam.mulPoly` multiplies the body of a `CircleFam` by the weight `(α x + β x ζ^n)^k`
(`z^k` with `z = a + κ ζ^e`, and `z - a = κ ζ^e`). `byParts_gen` is the by-parts finite part for ANY principal
polynomial of the primitive (no degree restriction): `∫_{t₁}^{1-ε} V ω` with `ω` the constant velocity. -/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology MeasureTheory intervalIntegral Finset Complex

namespace CircleFam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : CircleFam E)

/-- Multiply the body by a family `W`, holomorphic in `ζ` and `C¹` in `x` on the circle. -/
noncomputable def mulW (W : E → ℂ → ℂ) (W' : E → ℂ → E →L[ℝ] ℂ)
    (hWC : ∀ x ∈ F.C, ContinuousOn (W x) (Metric.closedBall 0 F.R))
    (hWD : ∀ x ∈ F.C, DifferentiableOn ℂ (W x) (Metric.ball 0 F.R))
    (hWF : ∀ x ∈ F.C, ∀ ζ : ℂ, ‖ζ‖ = F.R → HasFDerivWithinAt (fun y => W y ζ) (W' x ζ) F.C x)
    (hWJ : ContinuousOn (fun p : E × ℂ => W p.1 p.2) (F.C ×ˢ Metric.sphere 0 F.R))
    (hWJ' : ContinuousOn (fun p : E × ℂ => W' p.1 p.2) (F.C ×ˢ Metric.sphere 0 F.R)) : CircleFam E :=
  { F with
    body := fun x ζ => F.body x ζ * W x ζ
    body' := fun x ζ => F.body x ζ • W' x ζ + W x ζ • F.body' x ζ
    hbodyC := fun x hx => (F.hbodyC x hx).mul (hWC x hx)
    hbodyD := fun x hx => (F.hbodyD x hx).mul (hWD x hx)
    hbodyF := fun x hx ζ hζ => (F.hbodyF x hx ζ hζ).mul (hWF x hx ζ hζ)
    hbodyJ := F.hbodyJ.mul hWJ
    hbodyJ' := (F.hbodyJ.smul hWJ').add (hWJ.smul F.hbodyJ') }

theorem mulW_body (W : E → ℂ → ℂ) (W' : E → ℂ → E →L[ℝ] ℂ) {hWC hWD hWF hWJ hWJ'} (x : E) :
    (F.mulW W W' hWC hWD hWF hWJ hWJ').body x = fun ζ => F.body x ζ * W x ζ := rfl

theorem mulW_C (W : E → ℂ → ℂ) (W' : E → ℂ → E →L[ℝ] ℂ) {hWC hWD hWF hWJ hWJ'} :
    (F.mulW W W' hWC hWD hWF hWJ hWJ').C = F.C := rfl

theorem mulW_τs (W : E → ℂ → ℂ) (W' : E → ℂ → E →L[ℝ] ℂ) {hWC hWD hWF hWJ hWJ'} :
    (F.mulW W W' hWC hWD hWF hWJ hWJ').τs = F.τs := rfl

/-- The polynomial weight `(α x + β x ζ^n)^k`. -/
noncomputable def mulPoly (α β : E → ℂ) (α' β' : E → E →L[ℝ] ℂ) (n k : ℕ)
    (hα : ∀ x ∈ F.C, HasFDerivWithinAt α (α' x) F.C x) (hβ : ∀ x ∈ F.C, HasFDerivWithinAt β (β' x) F.C x)
    (hα' : ContinuousOn α' F.C) (hβ' : ContinuousOn β' F.C) : CircleFam E :=
  F.mulW (fun x ζ => (α x + β x * ζ ^ n) ^ k)
    (fun x ζ => ((k : ℂ) * (α x + β x * ζ ^ n) ^ (k - 1)) • (α' x + ζ ^ n • β' x))
    (fun x _ => by fun_prop) (fun x _ => by fun_prop)
    (fun x hx ζ _ => by
      have hg : HasFDerivWithinAt (fun y => α y + β y * ζ ^ n) (α' x + ζ ^ n • β' x) F.C x :=
        (hα x hx).add ((hβ x hx).mul_const (ζ ^ n))
      exact hasFDerivWithinAt_comp_C (h := fun u : ℂ => u ^ k) (hasDerivAt_pow k (α x + β x * ζ ^ n)) hg)
    (by
      have hαc : ContinuousOn α F.C := fun x hx => (hα x hx).continuousWithinAt
      have hβc : ContinuousOn β F.C := fun x hx => (hβ x hx).continuousWithinAt
      have h1 : ContinuousOn (fun p : E × ℂ => α p.1) (F.C ×ˢ Metric.sphere 0 F.R) :=
        hαc.comp continuousOn_fst (fun p hp => hp.1)
      have h2 : ContinuousOn (fun p : E × ℂ => β p.1) (F.C ×ˢ Metric.sphere 0 F.R) :=
        hβc.comp continuousOn_fst (fun p hp => hp.1)
      exact (h1.add (h2.mul ((continuous_snd.pow n).continuousOn))).pow k)
    (by
      have hαc : ContinuousOn α F.C := fun x hx => (hα x hx).continuousWithinAt
      have hβc : ContinuousOn β F.C := fun x hx => (hβ x hx).continuousWithinAt
      have h1 : ContinuousOn (fun p : E × ℂ => α p.1) (F.C ×ˢ Metric.sphere 0 F.R) :=
        hαc.comp continuousOn_fst (fun p hp => hp.1)
      have h2 : ContinuousOn (fun p : E × ℂ => β p.1) (F.C ×ˢ Metric.sphere 0 F.R) :=
        hβc.comp continuousOn_fst (fun p hp => hp.1)
      have h3 : ContinuousOn (fun p : E × ℂ => α' p.1) (F.C ×ˢ Metric.sphere 0 F.R) :=
        hα'.comp continuousOn_fst (fun p hp => hp.1)
      have h4 : ContinuousOn (fun p : E × ℂ => β' p.1) (F.C ×ˢ Metric.sphere 0 F.R) :=
        hβ'.comp continuousOn_fst (fun p hp => hp.1)
      have hw : ContinuousOn (fun p : E × ℂ => α p.1 + β p.1 * p.2 ^ n) (F.C ×ˢ Metric.sphere 0 F.R) :=
        h1.add (h2.mul ((continuous_snd.pow n).continuousOn))
      exact ((continuousOn_const.mul (hw.pow (k - 1))).smul
        (h3.add (((continuous_snd.pow n).continuousOn).smul h4))))

theorem mulPoly_body (α β : E → ℂ) (α' β' : E → E →L[ℝ] ℂ) (n k : ℕ) {hα hβ hα' hβ'} (x : E) :
    (F.mulPoly α β α' β' n k hα hβ hα' hβ').body x = fun ζ => F.body x ζ * (α x + β x * ζ ^ n) ^ k := rfl

theorem mulPoly_C (α β : E → ℂ) (α' β' : E → E →L[ℝ] ℂ) (n k : ℕ) {hα hβ hα' hβ'} :
    (F.mulPoly α β α' β' n k hα hβ hα' hβ').C = F.C := rfl

theorem mulPoly_τs (α β : E → ℂ) (α' β' : E → E →L[ℝ] ℂ) (n k : ℕ) {hα hβ hα' hβ'} :
    (F.mulPoly α β α' β' n k hα hβ hα' hβ').τs = F.τs := rfl

end CircleFam

end CatalanCore.Uniform.Decay.Machine.Eval

namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology MeasureTheory intervalIntegral Finset Complex Polynomial
open CatalanCore.Uniform.Decay.Machine (tendsto_eps_mul_eval tendsto_eps_mul_log)

/-- The by-parts finite part for ANY principal polynomial of the primitive. With `B ε = -vel ε` exactly,
`I_V ε = -vel ε (V₁ + I_G ε) - K - I_Z ε`: the principal polynomial of `I_V` is `-P' - vel (Q - Q₀)`,
`Q = P /ₘ X^e` (the part of `P` of degree `≥ e`, shifted), the constant `-vel P.coeff e - K - L'`. -/
theorem byParts_gen {e : ℕ} (he : 0 < e) {IG IZ IV : ℝ → ℂ} {P P' : ℂ[X]} {r r' L L' : ℂ}
    (hG : HasFinitePartE e IG P r L) (hZ : HasFinitePartE e IZ P' r' L') {vel V₁ K : ℂ} {c : ℝ}
    (hc : 0 < c) (hI : ∀ ε ∈ Set.Ioo 0 c, IV ε = (-vel * (ε : ℂ)) * (V₁ + IG ε) - K - IZ ε) :
    HasFinitePartE e IV (-P' - Polynomial.C vel * ((P /ₘ X ^ e) - Polynomial.C ((P /ₘ X ^ e).coeff 0)))
      (-r') (-vel * P.coeff e - K - L') := by
  set Q : ℂ[X] := P /ₘ X ^ e with hQ
  set Plow : ℂ[X] := P %ₘ X ^ e with hPlow
  have hmon : (X ^ e : ℂ[X]).Monic := monic_X_pow e
  have hdecomp : Plow + X ^ e * Q = P := modByMonic_add_div P (X ^ e)
  have hlowdeg : ∀ m, e ≤ m → Plow.coeff m = 0 := by
    intro m hm
    have hd := degree_modByMonic_lt P hmon
    rw [degree_X_pow] at hd
    exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hd (by exact_mod_cast hm))
  have hQ0 : Q.coeff 0 = P.coeff e := by
    have h1 : P.coeff e = Plow.coeff e + (X ^ e * Q).coeff e := by
      rw [← coeff_add, hdecomp]
    rw [hlowdeg e le_rfl, zero_add, coeff_X_pow_mul'] at h1
    simpa using h1.symm
  refine ⟨by simp [hZ.1], ?_⟩
  have hε : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have t1 := hε.mul_const V₁
  have t2 := hε.mul hG.2
  have t3 := tendsto_eps_mul_eval he Plow hlowdeg
  have t4 := tendsto_eps_mul_log.const_mul r
  have t5 := hZ.2
  have hsum := (((((t1.add t2).add t3).add t4).const_mul (-vel)).add_const
    (-vel * Q.coeff 0 - K)).sub t5
  have hlimeq : (-vel) * (0 * V₁ + 0 * L + 0 + r * 0) + (-vel * Q.coeff 0 - K) - L' =
      -vel * P.coeff e - K - L' := by
    rw [hQ0]; ring
  rw [← hlimeq]
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hc] with ε hε'
  have hε0 : 0 < ε := hε'.1
  rw [hI ε hε']
  set s : ℂ := (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) with hs
  have hse : (ε : ℂ) * s ^ e = 1 := by
    have h1 : (ε ^ ((e : ℝ)⁻¹)) ^ e = ε := Real.rpow_inv_natCast_pow hε0.le he.ne'
    have h2 : 0 < ε ^ ((e : ℝ)⁻¹) := Real.rpow_pos_of_pos hε0 _
    rw [hs, ← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_pow, h1]
    rw [mul_inv_cancel₀ hε0.ne']
    simp
  have hP : P.eval s = Plow.eval s + s ^ e * Q.eval s := by
    conv_lhs => rw [← hdecomp]
    simp [eval_add, eval_mul, eval_pow, eval_X]
  simp only [eval_sub, eval_neg, eval_mul, eval_C]
  rw [hP]
  linear_combination (vel * Q.eval s) * hse

end CatalanCore.Uniform.Decay.Machine.Eval
