module

public import CatalanCore.Uniform.Decay.Machine.Eval.ReduceLeg

@[expose] public section

/-!# ev-reduce: genus one, the Hermite-type reduction on `Y^2 = Q(u)`

A leg integral `∫ R(u) du / Y` on the (quotient) curve `Y^2 = Q(u)` splits as
`R = Σ c_j b_j + S' Q + S Q'/2` (the canonical terms `b_j` plus an exact differential), because
`d(S Y)/du = (S' Q + S Q'/2) / Y`. The identity `R = …` is a rational identity in `u` and the parameters,
certified by `ReduceCert` (cleared denominators over `ℚ(i)`); here it is used pointwise along the lifted leg.
The `u` here is the uniformizer of the model (the base coordinate, or a rational function of it for a
quotient), so the same theorem serves every genus through its quotient: `u'` is the derivative of the path
(a velocity for the base coordinate itself).

The canonical integrals `∫ b_j(u) du / Y` are the Carlson terms: `ReduceCarlson` states what remains.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open MeasureTheory Set Filter Topology

/-- The exact differential: `d/dt (S(u) Y) = (S'(u) Q(u) + S(u) Q'(u)/2) u' / Y` along a path with
`Y² = Q(u)`, `Y ≠ 0` at the point. -/
theorem exact_differential_pointwise {Q Q' S S' : ℂ → ℂ} {u Y : ℝ → ℂ} {u' : ℂ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hY : DifferentiableAt ℝ Y t)
    (hYQ : ∀ᶠ s in 𝓝 t, Y s ^ 2 = Q (u s)) (hY0 : Y t ≠ 0)
    (hQ : HasDerivAt Q (Q' (u t)) (u t)) (hS : HasDerivAt S (S' (u t)) (u t)) :
    HasDerivAt (fun s => S (u s) * Y s)
      ((S' (u t) * Q (u t) + S (u t) * Q' (u t) / 2) * u' / Y t) t := by
  have hYd : HasDerivAt Y (deriv Y t) t := hY.hasDerivAt
  have hQu : HasDerivAt (fun s => Q (u s)) (u' • Q' (u t)) t := hQ.scomp t hu
  have hSu : HasDerivAt (fun s => S (u s)) (u' • S' (u t)) t := hS.scomp t hu
  have hsq : HasDerivAt (fun s => Y s ^ 2) (2 * Y t * deriv Y t) t :=
    (hYd.fun_pow 2).congr_deriv (by push_cast; ring)
  have hsq' : HasDerivAt (fun s => Y s ^ 2) (u' • Q' (u t)) t :=
    hQu.congr_of_eventuallyEq hYQ
  have hderiv : 2 * Y t * deriv Y t = u' * Q' (u t) := by
    have := hsq.unique hsq'
    simpa [smul_eq_mul] using this
  have hQt : Q (u t) = Y t ^ 2 := (hYQ.self_of_nhds).symm
  have hY' : deriv Y t = u' * Q' (u t) / (2 * Y t) := by
    have h2 : (2 : ℂ) * Y t ≠ 0 := mul_ne_zero two_ne_zero hY0
    rw [eq_div_iff h2]
    linear_combination hderiv
  have key : (S' (u t) * Q (u t) + S (u t) * Q' (u t) / 2) * u' / Y t =
      u' * S' (u t) * Y t + S (u t) * deriv Y t := by
    rw [hQt, hY']
    field_simp
  have h' : HasDerivAt (fun s => S (u s) * Y s) ((u' • S' (u t)) * Y t + S (u t) * deriv Y t) t :=
    hSu.mul hYd
  refine h'.congr_deriv ?_
  rw [smul_eq_mul, key]

/-- SOUNDNESS (genus one, or any genus through its quotient). Along the lifted leg let `u` be the
uniformizer path with `Y² = Q(u)`, `Y ≠ 0` on the open leg, the integrand `g = R(u) u' / Y` (the model
identity, certified), and `R = Σ c_j b_j + S' Q + S Q'/2` (the rational identity, certified). Then the leg
integral is the sum of the canonical integrals plus the end values of the exact term `S(u) Y`. -/
theorem hermite_leg_sound {a b : ℝ} (hab : a < b) {m : ℕ} (c : Fin m → ℂ) (basis : Fin m → ℂ → ℂ)
    (Q Q' S S' R : ℂ → ℂ) (u Y u' g : ℝ → ℂ) {ya yb : ℂ}
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hY : ∀ t ∈ Ioo a b, DifferentiableAt ℝ Y t)
    (hYQ : ∀ t ∈ Ioo a b, Y t ^ 2 = Q (u t)) (hY0 : ∀ t ∈ Ioo a b, Y t ≠ 0)
    (hQ : ∀ t ∈ Ioo a b, HasDerivAt Q (Q' (u t)) (u t))
    (hS : ∀ t ∈ Ioo a b, HasDerivAt S (S' (u t)) (u t))
    (hg : ∀ t ∈ Ioo a b, g t = R (u t) * u' t / Y t)
    (hR : ∀ t ∈ Ioo a b,
      R (u t) = ∑ j, c j * basis j (u t) + S' (u t) * Q (u t) + S (u t) * Q' (u t) / 2)
    (hgi : IntervalIntegrable g volume a b)
    (hφ : ∀ j, IntervalIntegrable (fun t => basis j (u t) * u' t / Y t) volume a b)
    (ha : Tendsto (fun t => S (u t) * Y t) (𝓝[>] a) (𝓝 ya))
    (hb : Tendsto (fun t => S (u t) * Y t) (𝓝[<] b) (𝓝 yb)) :
    ∫ t in a..b, g t = (∑ j, c j * ∫ t in a..b, basis j (u t) * u' t / Y t) + (yb - ya) := by
  refine leg_decomp hab c (fun j t => basis j (u t) * u' t / Y t) g (fun t => S (u t) * Y t)
    ?_ hgi hφ ha hb
  intro t ht
  have hYev : ∀ᶠ s in 𝓝 t, Y s ^ 2 = Q (u s) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hYQ s hs
  have h := exact_differential_pointwise (hu t ht) (hY t ht) hYev (hY0 t ht) (hQ t ht) (hS t ht)
  refine h.congr_deriv ?_
  rw [hg t ht, hR t ht]
  have hy := hY0 t ht
  have this2 : (∑ j, c j * basis j (u t)) * u' t / Y t =
      ∑ j, c j * (basis j (u t) * u' t / Y t) := by
    rw [Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  linear_combination (-1 : ℂ) * this2

#print axioms exact_differential_pointwise
#print axioms hermite_leg_sound

end CatalanCore.Uniform.Decay.Machine.Eval
