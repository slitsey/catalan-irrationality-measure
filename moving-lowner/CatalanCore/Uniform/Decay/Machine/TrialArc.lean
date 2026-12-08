module

public import CatalanCore.Uniform.Decay.Machine.ArcCert
public import CatalanCore.Uniform.Decay.Machine.ArcODE
public import CatalanCore.Uniform.Decay.Machine.Eval.Poly
public import CatalanCore.Uniform.Decay.Machine.CurveCalculus
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public section

/-!# The free arcs of the trial (df04-bind, 6 Dec arc redesign)

An arc is a solution on `[0, L]` of the arc ODE `(z, y, Θ)' = (i Θ̄/|Θ|, -(P_z/P_y) z', F'' z')` with `L`
and the tube of the solution certified by data (`ArcCert`) and a computed Boolean (`ArcCert.check`): ball
enclosures of `P_z/P_y`, `F''` and `Θ` on the tube give the bound `M` of the field, `len · M < rK - r0` keeps
the solution in the tube (`arc_ode_exists`, Picard-Lindelöf), a Krawczyk disc gives the seed on the surface,
and a direction `e` with `Im (e Θ) > 0` on the tube makes the arc a graph, hence simple.
-/
namespace CatalanCore.Uniform.Decay.Machine

open Metric Set Filter Topology CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Machine.Eval

/-- The fixed-point scale of the arc certificates. -/
def arcScale : ℕ := Eval.scaleOf 128

theorem arcScale_pos : 0 < arcScale := Eval.scaleOf_pos 128

/-- The field of the arc ODE, with `z' = i Θ̄ / |Θ|`. -/
noncomputable def IntrinsicSolvedCurveData.arcField {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (x : Fin n → ℝ) (u : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  let z' : ℂ := Complex.I * (starRingEnd ℂ) u.2.2 / (‖u.2.2‖ : ℂ)
  (z', -((c.form.poly.pder .z).eval x u.1 u.2.1 / (c.form.poly.pder .y).eval x u.1 u.2.1) * z',
    c.form.secondDerivative.value x u.1 u.2.1 * z')

/-- The arc direction `o = i Θ̄ / |Θ|` (the ODE's `z'`) makes `Θ o / (π i)` equal to `|Θ| / π`: real and
positive. This is the oriented positivity content of `arcCheck_sound`, by construction of the arc field. -/
theorem arc_direction_positive {Θ : ℂ} (hΘ : Θ ≠ 0) :
    ‖Complex.I * (starRingEnd ℂ) Θ / (‖Θ‖ : ℂ)‖ = 1 ∧
      (Θ * (Complex.I * (starRingEnd ℂ) Θ / (‖Θ‖ : ℂ)) / (Real.pi * Complex.I)).im = 0 ∧
      0 < (Θ * (Complex.I * (starRingEnd ℂ) Θ / (‖Θ‖ : ℂ)) / (Real.pi * Complex.I)).re := by
  have hn : (0 : ℝ) < ‖Θ‖ := norm_pos_iff.mpr hΘ
  have hnc : (‖Θ‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have key : Θ * (Complex.I * (starRingEnd ℂ) Θ / (‖Θ‖ : ℂ)) / (Real.pi * Complex.I) =
      ((‖Θ‖ / Real.pi : ℝ) : ℂ) := by
    have h2 : Θ * (starRingEnd ℂ) Θ = ((‖Θ‖ : ℝ) : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    push_cast
    field_simp
    linear_combination h2
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_conj, Complex.norm_real, norm_norm, one_mul,
      div_self hn.ne']
  · rw [key, Complex.ofReal_im]
  · rw [key, Complex.ofReal_re]; positivity

namespace ArcCert

/-- The ball of a fixed-point centre with radius `r` (units of `1/arcScale`). -/
def ball (p : Int × Int) (r : ℕ) : FBall := ⟨p.1, p.2, r⟩

/-- The bound `M` (units of `1/arcScale`) of the field on the tube, from ball enclosures of `P_z / P_y`
and `F''`; `none` unless `P_y` and the denominator of `F''` are excluded from zero on the tube. The first
component of the field has norm `1`. -/
def speed? {n : ℕ} (a : ArcCert) (c : IntrinsicSolvedCurveData n) (xs : Fin n → FBall) : Option ℕ :=
  match FBall.div? arcScale ((c.form.poly.pder .z).evalBall arcScale xs (ball a.z0 a.rK) (ball a.y0 a.rK))
      ((c.form.poly.pder .y).evalBall arcScale xs (ball a.z0 a.rK) (ball a.y0 a.rK)) with
  | none => none
  | some q =>
    match c.form.secondDerivative.evalBall? arcScale xs (ball a.z0 a.rK) (ball a.y0 a.rK) with
    | none => none
    | some f => some (max arcScale (max (q.l1 + q.rad) (f.l1 + f.rad)))

/-- The computed check of an arc certificate. -/
def check {n : ℕ} (a : ArcCert) (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n) : Bool :=
  let xs := b.toBalls arcScale
  krawczykDisc arcScale c.form.poly xs (ball a.z0 0) (ball a.y0 a.r0) &&
  (FBall.inv? arcScale (ball a.t0 a.rK)).isSome &&
  (match speed? a c xs with
    | none => false
    | some M => decide (0 < a.len ∧ a.r0 ≤ a.rK ∧ a.len * (M : ℚ) < (a.rK : ℚ) - (a.r0 : ℚ))) &&
  decide (((FBall.mul arcScale (ball a.dir 0) (ball a.t0 a.rK)).rad : ℤ) <
    (FBall.mul arcScale (ball a.dir 0) (ball a.t0 a.rK)).im)

/-- The centre of the tube. -/
noncomputable def center (a : ArcCert) : ℂ × ℂ × ℂ :=
  ((ball a.z0 0).cen arcScale, (ball a.y0 0).cen arcScale, (ball a.t0 0).cen arcScale)

/-- The start points: `z` is the centre, `y` and `Θ` in the seed discs, on the surface. -/
def Seed {n : ℕ} (a : ArcCert) (c : IntrinsicSolvedCurveData n) (x : Fin n → ℝ)
    (u : ℂ × ℂ × ℂ) : Prop :=
  u.1 = (ball a.z0 0).cen arcScale ∧ (ball a.y0 a.r0).Contains arcScale u.2.1 ∧
    (ball a.t0 a.r0).Contains arcScale u.2.2 ∧ c.form.poly.eval x u.1 u.2.1 = 0

/-- `u` solves the arc ODE on `[0, len]` from `u0`, inside the tube. -/
def IsSol {n : ℕ} (a : ArcCert) (c : IntrinsicSolvedCurveData n) (x : Fin n → ℝ)
    (u0 : ℂ × ℂ × ℂ) (γ : ℝ → ℂ × ℂ × ℂ) : Prop :=
  γ 0 = u0 ∧ ∀ s ∈ Icc (0 : ℝ) a.len, γ s ∈ closedBall a.center ((a.rK : ℝ) / arcScale) ∧
    HasDerivWithinAt γ (c.arcField x (γ s)) (Icc 0 a.len) s

/-- `P` is smooth as a function of `(z, y)` (the same statement as `CurvePoly.contDiff_eval`, kept local so
that this file does not import the period layer). -/
theorem arc_contDiff_eval {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) {m : WithTop ℕ∞} :
    ContDiff ℂ m (fun p : ℂ × ℂ => P.eval x p.1 p.2) := by
  unfold CurvePoly.eval
  refine ContDiff.sum fun k _ => ?_
  have h1 : ContDiff ℂ m (fun z : ℂ => cpolyAt (P.coeff k) x z) :=
    Differentiable.contDiff (fun z => (hasDerivAt_cpolyAt_z (P.coeff k) x z).differentiableAt)
  exact (h1.comp contDiff_fst).mul (contDiff_snd.pow _)

/-- The arc field is `C¹` where `Θ`, `P_y` and the denominator of `F''` do not vanish. -/
theorem arcField_contDiffAt {n : ℕ} (c : IntrinsicSolvedCurveData n) (x : Fin n → ℝ) {u : ℂ × ℂ × ℂ}
    (hΘ : u.2.2 ≠ 0) (hy : (c.form.poly.pder .y).eval x u.1 u.2.1 ≠ 0)
    (hd : c.form.secondDerivative.den.eval x u.1 u.2.1 ≠ 0) :
    ContDiffAt ℝ 1 (c.arcField x) u := by
  have hproj : ContDiff ℂ 1 (fun u : ℂ × ℂ × ℂ => ((u.1, u.2.1) : ℂ × ℂ)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hA : ContDiffAt ℝ 1 (fun u : ℂ × ℂ × ℂ => -((c.form.poly.pder .z).eval x u.1 u.2.1 /
      (c.form.poly.pder .y).eval x u.1 u.2.1)) u := by
    have h := ((((arc_contDiff_eval (c.form.poly.pder .z) x).comp hproj).contDiffAt (x := u)).div
      (((arc_contDiff_eval (c.form.poly.pder .y) x).comp hproj).contDiffAt (x := u)) hy).neg
    exact h.restrict_scalars ℝ
  have hF : ContDiffAt ℝ 1 (fun u : ℂ × ℂ × ℂ => c.form.secondDerivative.value x u.1 u.2.1) u := by
    have h := (((arc_contDiff_eval c.form.secondDerivative.num x).comp hproj).contDiffAt (x := u)).div
      (((arc_contDiff_eval c.form.secondDerivative.den x).comp hproj).contDiffAt (x := u)) hd
    exact h.restrict_scalars ℝ
  have hc : ContDiff ℝ 1 (fun u : ℂ × ℂ × ℂ => (starRingEnd ℂ) u.2.2) :=
    Complex.conjCLE.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hn : ContDiffAt ℝ 1 (fun u : ℂ × ℂ × ℂ => ‖u.2.2‖) u :=
    (contDiffAt_norm ℝ hΘ).comp u (contDiff_snd.comp contDiff_snd).contDiffAt
  have hn' : ContDiffAt ℝ 1 (fun u : ℂ × ℂ × ℂ => ((‖u.2.2‖ : ℝ) : ℂ)) u :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp u hn
  have hz : ContDiffAt ℝ 1 (fun u : ℂ × ℂ × ℂ =>
      Complex.I * (starRingEnd ℂ) u.2.2 / ((‖u.2.2‖ : ℝ) : ℂ)) u := by
    simp only [div_eq_mul_inv]
    exact (contDiffAt_const.mul hc.contDiffAt).mul
      (hn'.inv (by exact_mod_cast (norm_ne_zero_iff.mpr hΘ)))
  unfold IntrinsicSolvedCurveData.arcField
  exact hz.prodMk ((hA.mul hz).prodMk (hF.mul hz))

/-- The field's norm on the tube. -/
theorem arcField_norm_le {n : ℕ} (c : IntrinsicSolvedCurveData n) (x : Fin n → ℝ) {u : ℂ × ℂ × ℂ}
    (hΘ : u.2.2 ≠ 0) {B : ℝ}
    (h1 : ‖(c.form.poly.pder .z).eval x u.1 u.2.1 / (c.form.poly.pder .y).eval x u.1 u.2.1‖ ≤ B)
    (h2 : ‖c.form.secondDerivative.value x u.1 u.2.1‖ ≤ B) (hB : 1 ≤ B) :
    ‖c.arcField x u‖ ≤ B := by
  have hz := (arc_direction_positive hΘ).1
  unfold IntrinsicSolvedCurveData.arcField
  simp only [Prod.norm_def]
  refine max_le (by rw [hz]; exact hB) (max_le ?_ ?_)
  · rw [norm_mul, norm_neg, hz, mul_one]; exact h1
  · rw [norm_mul, hz, mul_one]; exact h2

/-- Membership in the tube gives membership in the three tube balls. -/
theorem tube_contains (a : ArcCert) {u : ℂ × ℂ × ℂ}
    (hu : u ∈ closedBall a.center ((a.rK : ℝ) / arcScale)) :
    (ball a.z0 a.rK).Contains arcScale u.1 ∧ (ball a.y0 a.rK).Contains arcScale u.2.1 ∧
      (ball a.t0 a.rK).Contains arcScale u.2.2 := by
  rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff] at hu
  obtain ⟨h1, h2, h3⟩ := hu
  refine ⟨?_, ?_, ?_⟩
  · show ‖u.1 - FBall.cen arcScale (ball a.z0 a.rK)‖ ≤ (a.rK : ℝ) / arcScale
    rw [← dist_eq_norm]; exact h1
  · show ‖u.2.1 - FBall.cen arcScale (ball a.y0 a.rK)‖ ≤ (a.rK : ℝ) / arcScale
    rw [← dist_eq_norm]; exact h2
  · show ‖u.2.2 - FBall.cen arcScale (ball a.t0 a.rK)‖ ≤ (a.rK : ℝ) / arcScale
    rw [← dist_eq_norm]; exact h3

/-- What the speed bound gives at a point of the tube. -/
theorem speed?_spec {n : ℕ} (a : ArcCert) (c : IntrinsicSolvedCurveData n) {xs : Fin n → FBall} {M : ℕ}
    (h : speed? a c xs = some M) {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains arcScale (x j))
    {u : ℂ × ℂ × ℂ} (hu : u ∈ closedBall a.center ((a.rK : ℝ) / arcScale)) :
    (c.form.poly.pder .y).eval x u.1 u.2.1 ≠ 0 ∧ c.form.secondDerivative.den.eval x u.1 u.2.1 ≠ 0 ∧
      ‖(c.form.poly.pder .z).eval x u.1 u.2.1 / (c.form.poly.pder .y).eval x u.1 u.2.1‖ ≤
        (M : ℝ) / arcScale ∧
      ‖c.form.secondDerivative.value x u.1 u.2.1‖ ≤ (M : ℝ) / arcScale ∧ arcScale ≤ M := by
  obtain ⟨hz, hy, -⟩ := tube_contains a hu
  have hS := arcScale_pos
  have hS' : (0 : ℝ) < arcScale := by exact_mod_cast hS
  unfold speed? at h
  split at h
  · simp at h
  · rename_i q hq
    split at h
    · simp at h
    · rename_i f hf
      have hM : max arcScale (max (q.l1 + q.rad) (f.l1 + f.rad)) = M := by simpa using h
      have h1 : q.l1 + q.rad ≤ M := by rw [← hM]; exact (le_max_left _ _).trans (le_max_right _ _)
      have h2 : f.l1 + f.rad ≤ M := by rw [← hM]; exact (le_max_right _ _).trans (le_max_right _ _)
      obtain ⟨hPy, hqc⟩ := FBall.div?_sound hS
        ((c.form.poly.pder .z).evalBall_sound hS hxs hz hy)
        ((c.form.poly.pder .y).evalBall_sound hS hxs hz hy) hq
      obtain ⟨hden, hfc⟩ := c.form.secondDerivative.evalBall?_sound hS hxs hz hy hf
      refine ⟨hPy, hden, ?_, ?_, ?_⟩
      · refine (Eval.norm_le_l1_add hS hqc).trans ?_
        exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hS'.le
      · refine (Eval.norm_le_l1_add hS hfc).trans ?_
        exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hS'.le
      · rw [← hM]; exact le_max_left _ _

/-- The facts the check gives: the bound, the exclusion of zeros on the tube, and the direction. -/
theorem check_spec {n : ℕ} (a : ArcCert) (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n)
    (h : a.check c b = true) {x : Fin n → ℝ} (hx : b.Mem x) :
    ∃ M : ℕ, a.len * (M : ℚ) < (a.rK : ℚ) - (a.r0 : ℚ) ∧ 0 ≤ a.len ∧ a.r0 ≤ a.rK ∧
      ∀ u ∈ closedBall a.center ((a.rK : ℝ) / arcScale),
        u.2.2 ≠ 0 ∧ (c.form.poly.pder .y).eval x u.1 u.2.1 ≠ 0 ∧
          c.form.secondDerivative.den.eval x u.1 u.2.1 ≠ 0 ∧
          ‖c.arcField x u‖ ≤ (M : ℝ) / arcScale ∧
          0 < ((ball a.dir 0).cen arcScale * u.2.2).im := by
  have hS := arcScale_pos
  have hS' : (0 : ℝ) < arcScale := by exact_mod_cast hS
  have hxs := CertifiedParameters.toBalls_contains hS hx
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk, hT⟩, hM⟩, hdir⟩ := h
  rcases hsp : speed? a c (b.toBalls arcScale) with _ | M
  · rw [hsp] at hM; simp at hM
  · rw [hsp] at hM
    simp only [decide_eq_true_eq] at hM
    obtain ⟨hl0', hr, hlt⟩ := hM
    have hl0 : 0 ≤ a.len := hl0'.le
    obtain ⟨rT, hrT⟩ := Option.isSome_iff_exists.mp hT
    refine ⟨M, hlt, hl0, hr, fun u hu => ?_⟩
    obtain ⟨-, -, htc⟩ := tube_contains a hu
    obtain ⟨hΘ, -⟩ := FBall.inv?_sound hS htc hrT
    obtain ⟨hy, hd, h1, h2, hMS⟩ := speed?_spec a c hsp hxs hu
    have hMS' : (1 : ℝ) ≤ (M : ℝ) / arcScale := by
      rw [le_div_iff₀ hS']; exact_mod_cast (by simpa using hMS : arcScale ≤ M)
    refine ⟨hΘ, hy, hd, arcField_norm_le c x hΘ h1 h2 hMS', ?_⟩
    have hW := FBall.mul_sound hS (FBall.contains_cen hS (ball a.dir 0)) htc
    have him := (Complex.abs_im_le_norm _).trans hW
    have hlt' : (((FBall.mul arcScale (ball a.dir 0) (ball a.t0 a.rK)).rad : ℕ) : ℝ) <
        (((FBall.mul arcScale (ball a.dir 0) (ball a.t0 a.rK)).im : ℤ) : ℝ) := by exact_mod_cast hdir
    rw [abs_le] at him
    simp only [Complex.sub_im, FBall.cen_im] at him
    have : ((FBall.mul arcScale (ball a.dir 0) (ball a.t0 a.rK)).im : ℝ) / arcScale -
        ((FBall.mul arcScale (ball a.dir 0) (ball a.t0 a.rK)).rad : ℝ) / arcScale > 0 := by
      rw [← sub_div]; exact div_pos (by linarith) hS'
    linarith [him.1]

/-- The arc has positive length. -/
theorem check_len_pos {n : ℕ} (a : ArcCert) (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n)
    (h : a.check c b = true) : 0 < a.len := by
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, -⟩, hM⟩, -⟩ := h
  rcases hsp : speed? a c (b.toBalls arcScale) with _ | M
  · rw [hsp] at hM; simp at hM
  · rw [hsp] at hM
    simp only [decide_eq_true_eq] at hM
    exact hM.1

/-- A start point exists. -/
theorem exists_seed {n : ℕ} (a : ArcCert) (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n)
    (h : a.check c b = true) {x : Fin n → ℝ} (hx : b.Mem x) : ∃ u, a.Seed c x u := by
  have hS := arcScale_pos
  have hxs := CertifiedParameters.toBalls_contains hS hx
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk, -⟩, -⟩, -⟩ := h
  obtain ⟨⟨y, ⟨hy, hP⟩, -⟩, -⟩ := krawczykDisc_sound hS hxs
    (FBall.contains_cen hS (ball a.z0 0)) hk
  exact ⟨((ball a.z0 0).cen arcScale, y, (ball a.t0 0).cen arcScale), rfl, hy,
    FBall.contains_cen hS (ball a.t0 a.r0), hP⟩

/-- **The arc exists** on `[0, len]` from every start point, inside the tube. -/
theorem arc_exists {n : ℕ} (a : ArcCert) (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n)
    (h : a.check c b = true) {x : Fin n → ℝ} (hx : b.Mem x) {u : ℂ × ℂ × ℂ} (hu : a.Seed c x u) :
    ∃ γ, a.IsSol c x u γ := by
  have hS := arcScale_pos
  have hS' : (0 : ℝ) < arcScale := by exact_mod_cast hS
  obtain ⟨M, hlt, hl0, hr, hF⟩ := check_spec a c b h hx
  have hdist : dist u a.center ≤ (a.r0 : ℝ) / arcScale := by
    obtain ⟨hu1, hu2, hu3, -⟩ := hu
    rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [hu1]; show dist _ _ ≤ _
      simp only [ArcCert.center, dist_self]; positivity
    · rw [dist_eq_norm]; exact hu2
    · rw [dist_eq_norm]; exact hu3
  have hlt' : (a.r0 : ℝ) / arcScale + ((M : ℝ) / arcScale) * (a.len : ℝ) < (a.rK : ℝ) / arcScale := by
    have h1 : (a.len : ℝ) * (M : ℝ) < (a.rK : ℝ) - (a.r0 : ℝ) := by exact_mod_cast hlt
    have h2 : (M : ℝ) / arcScale * (a.len : ℝ) = ((a.len : ℝ) * M) / arcScale := by ring
    rw [h2, ← add_div, div_lt_div_iff_of_pos_right hS']
    linarith
  have hG : ContDiffOn ℝ 1 (c.arcField x) (closedBall a.center ((a.rK : ℝ) / arcScale)) := fun v hv =>
    (arcField_contDiffAt c x (hF v hv).1 (hF v hv).2.1 (hF v hv).2.2.1).contDiffWithinAt
  obtain ⟨γ, hγ0, hγ⟩ := arc_ode_exists (G := c.arcField x) (x₀ := a.center) (u := u)
    (a := (a.rK : ℝ) / arcScale) (r := (a.r0 : ℝ) / arcScale) (M := (M : ℝ) / arcScale)
    (L := (a.len : ℝ)) (by positivity) (by exact_mod_cast hl0) (by positivity) hG
    (fun v hv => (hF v hv).2.2.2.1) hdist hlt'
  exact ⟨γ, hγ0, fun s hs => ⟨(hγ s hs).2.1, (hγ s hs).2.2⟩⟩

/-- The first projection of a differentiable curve. -/
theorem hasDerivWithinAt_fst' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {f' : E × F} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt f f' s t) : HasDerivWithinAt (fun r => (f r).1) f'.1 s t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t h

/-- The second projection of a differentiable curve. -/
theorem hasDerivWithinAt_snd' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {f' : E × F} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt f f' s t) : HasDerivWithinAt (fun r => (f r).2) f'.2 s t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t h

/-- The Fréchet derivative of `P` in `(z, y)`: `P_z dz + P_y dy`. -/
theorem arc_hasFDerivAt_eval {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) (z y : ℂ) :
    HasFDerivAt (fun p : ℂ × ℂ => P.eval x p.1 p.2)
      (((P.pder .z).eval x z y) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        ((P.pder .y).eval x z y) • ContinuousLinearMap.snd ℂ ℂ ℂ) (z, y) := by
  have hc : ContDiff ℂ 1 (fun p : ℂ × ℂ => P.eval x p.1 p.2) := arc_contDiff_eval P x
  have hd : HasFDerivAt (fun p : ℂ × ℂ => P.eval x p.1 p.2)
      (fderiv ℂ (fun p : ℂ × ℂ => P.eval x p.1 p.2) (z, y)) (z, y) :=
    ((hc.differentiable one_ne_zero) (z, y)).hasFDerivAt
  set D := fderiv ℂ (fun p : ℂ × ℂ => P.eval x p.1 p.2) (z, y) with hD
  have h1 : D (1, 0) = (P.pder .z).eval x z y := by
    have hpath : HasDerivAt (fun w : ℂ => ((w, y) : ℂ × ℂ)) ((1, 0) : ℂ × ℂ) z :=
      (hasDerivAt_id' z).prodMk (hasDerivAt_const z y)
    have hc2 : HasDerivAt (fun w : ℂ => P.eval x w y) (D (1, 0)) z :=
      HasFDerivAt.comp_hasDerivAt (f := fun w : ℂ => ((w, y) : ℂ × ℂ)) z hd hpath
    exact hc2.unique (P.hasDerivAt_eval_z x z y)
  have h2 : D (0, 1) = (P.pder .y).eval x z y := by
    have hpath : HasDerivAt (fun w : ℂ => ((z, w) : ℂ × ℂ)) ((0, 1) : ℂ × ℂ) y :=
      (hasDerivAt_const y z).prodMk (hasDerivAt_id' y)
    have hc2 : HasDerivAt (fun w : ℂ => P.eval x z w) (D (0, 1)) y :=
      HasFDerivAt.comp_hasDerivAt (f := fun w : ℂ => ((z, w) : ℂ × ℂ)) y hd hpath
    exact hc2.unique (P.hasDerivAt_eval_y x z y)
  have hDeq : D = ((P.pder .z).eval x z y) • ContinuousLinearMap.fst ℂ ℂ ℂ +
      ((P.pder .y).eval x z y) • ContinuousLinearMap.snd ℂ ℂ ℂ := by
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_
    have hab : ((a, b) : ℂ × ℂ) = a • ((1 : ℂ), (0 : ℂ)) + b • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    calc D (a, b) = D (a • ((1 : ℂ), (0 : ℂ)) + b • ((0 : ℂ), (1 : ℂ))) := by rw [← hab]
      _ = a • D (1, 0) + b • D (0, 1) := by rw [map_add, map_smul, map_smul]
      _ = _ := by
        rw [h1, h2]
        first | (simp; done) | (simp; ring)
  rw [← hDeq]
  exact hd

section Sol

variable {n : ℕ} {a : ArcCert} {c : IntrinsicSolvedCurveData n} {b : CertifiedParameters n}
  {x : Fin n → ℝ} {u : ℂ × ℂ × ℂ} {γ : ℝ → ℂ × ℂ × ℂ}

theorem IsSol.continuousOn (hs : a.IsSol c x u γ) : ContinuousOn γ (Icc 0 (a.len : ℝ)) :=
  fun s hs' => (hs.2 s hs').2.continuousWithinAt

/-- The solution stays on the surface. -/
theorem IsSol.onSurface (h : a.check c b = true) (hx : b.Mem x) (hs : a.IsSol c x u γ)
    (hu : c.form.poly.eval x u.1 u.2.1 = 0) :
    ∀ s ∈ Icc (0 : ℝ) a.len, c.form.poly.eval x (γ s).1 (γ s).2.1 = 0 := by
  obtain ⟨M, -, hl0, -, hF⟩ := check_spec a c b h hx
  have hd : ∀ s ∈ Icc (0 : ℝ) a.len, HasDerivWithinAt
      (fun s => c.form.poly.eval x (γ s).1 (γ s).2.1) 0 (Icc 0 (a.len : ℝ)) s := by
    intro s hsI
    have hγ := (hs.2 s hsI).2
    have hproj : HasDerivWithinAt (fun s => ((γ s).1, (γ s).2.1))
        ((c.arcField x (γ s)).1, (c.arcField x (γ s)).2.1) (Icc 0 (a.len : ℝ)) s :=
      (hasDerivWithinAt_fst' hγ).prodMk (hasDerivWithinAt_fst' (hasDerivWithinAt_snd' hγ))
    have hD := (arc_hasFDerivAt_eval c.form.poly x (γ s).1 (γ s).2.1).restrictScalars ℝ
    have hcomp := hD.comp_hasDerivWithinAt s hproj
    have hy := (hF (γ s) (hs.2 s hsI).1).2.1
    have hval : ((((c.form.poly.pder .z).eval x (γ s).1 (γ s).2.1) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        ((c.form.poly.pder .y).eval x (γ s).1 (γ s).2.1) • ContinuousLinearMap.snd ℂ ℂ ℂ :
          ℂ × ℂ →L[ℂ] ℂ)) ((c.arcField x (γ s)).1, (c.arcField x (γ s)).2.1) = 0 := by
      simp only [IntrinsicSolvedCurveData.arcField, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]
      field_simp
      ring
    rw [ContinuousLinearMap.coe_restrictScalars', hval] at hcomp
    exact hcomp
  have hc : ContinuousOn (fun s => c.form.poly.eval x (γ s).1 (γ s).2.1) (Icc 0 (a.len : ℝ)) := by
    intro s hsI
    exact (hd s hsI).continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hc
    (fun s hsI => (hd s ⟨hsI.1, hsI.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hsI.2) (Icc_subset_Icc_left hsI.1)))
  intro s hsI
  rw [hconst s hsI, hs.1]
  exact hu

/-- `Re (ē i Θ̄/|Θ|) = Im (e Θ) / |Θ|`. -/
theorem re_conj_mul_zdir (e Θ : ℂ) :
    ((starRingEnd ℂ) e * (Complex.I * (starRingEnd ℂ) Θ / ((‖Θ‖ : ℝ) : ℂ))).re = (e * Θ).im / ‖Θ‖ := by
  have h : (starRingEnd ℂ) e * (Complex.I * (starRingEnd ℂ) Θ / ((‖Θ‖ : ℝ) : ℂ)) =
      (Complex.I * (starRingEnd ℂ) (e * Θ)) / ((‖Θ‖ : ℝ) : ℂ) := by
    rw [map_mul]; ring
  rw [h, Complex.div_ofReal_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The arc is a graph over the direction `e`: `z ∘ γ` is injective. -/
theorem IsSol.injOn (h : a.check c b = true) (hx : b.Mem x) (hs : a.IsSol c x u γ) :
    Set.InjOn (fun s => (γ s).1) (Icc (0 : ℝ) a.len) := by
  obtain ⟨M, -, hl0, -, hF⟩ := check_spec a c b h hx
  set e : ℂ := (ball a.dir 0).cen arcScale with he
  have hmono : StrictMonoOn (fun s => ((starRingEnd ℂ) e * (γ s).1).re) (Icc (0 : ℝ) a.len) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact (Complex.continuous_re.comp_continuousOn
        (continuousOn_const.mul ((continuous_fst.comp_continuousOn hs.continuousOn))))
    · intro s hsI
      rw [interior_Icc] at hsI
      have hsI' : s ∈ Icc (0 : ℝ) a.len := ⟨hsI.1.le, hsI.2.le⟩
      have hγ : HasDerivAt γ (c.arcField x (γ s)) s :=
        (hs.2 s hsI').2.hasDerivAt (Icc_mem_nhds hsI.1 hsI.2)
      have h1 : HasDerivAt (fun r => (γ r).1) (c.arcField x (γ s)).1 s :=
        (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt s hγ
      have h2 : HasDerivAt (fun r => (starRingEnd ℂ) e * (γ r).1)
          ((starRingEnd ℂ) e * (c.arcField x (γ s)).1) s := h1.const_mul _
      have h3 : HasDerivAt (fun r => ((starRingEnd ℂ) e * (γ r).1).re)
          ((starRingEnd ℂ) e * (c.arcField x (γ s)).1).re s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h2
      rw [h3.deriv]
      obtain ⟨hΘ, -, -, -, him⟩ := hF (γ s) (hs.2 s hsI').1
      show 0 < ((starRingEnd ℂ) e * (Complex.I * (starRingEnd ℂ) (γ s).2.2 /
        ((‖(γ s).2.2‖ : ℝ) : ℂ))).re
      rw [re_conj_mul_zdir]
      exact div_pos him (norm_pos_iff.mpr hΘ)
  intro s hs' t ht hst
  exact hmono.injOn hs' ht (by simp only [hst])

/-- The arc is `1`-Lipschitz in its first component (unit speed). -/
theorem IsSol.lipschitz (h : a.check c b = true) (hx : b.Mem x) (hs : a.IsSol c x u γ) :
    LipschitzOnWith 1 (fun s => (γ s).1) (Icc (0 : ℝ) a.len) := by
  obtain ⟨M, -, hl0, -, hF⟩ := check_spec a c b h hx
  refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := fun s => (c.arcField x (γ s)).1)
    (convex_Icc _ _) (fun s hsI => hasDerivWithinAt_fst' (hs.2 s hsI).2) (fun s hsI => ?_)
  have hΘ := (hF (γ s) (hs.2 s hsI).1).1
  have h1 := (arc_direction_positive hΘ).1
  show ‖Complex.I * (starRingEnd ℂ) (γ s).2.2 / ((‖(γ s).2.2‖ : ℝ) : ℂ)‖₊ ≤ 1
  rw [← NNReal.coe_le_coe]
  simpa using h1.le

/-- The arc has finite length (`H¹` of its support is finite). -/
theorem IsSol.hausdorff_lt_top (h : a.check c b = true) (hx : b.Mem x) (hs : a.IsSol c x u γ) :
    MeasureTheory.Measure.hausdorffMeasure 1 ((fun s => (γ s).1) '' Icc (0 : ℝ) a.len) < ⊤ := by
  have hl := (hs.lipschitz h hx).hausdorffMeasure_image_le (d := 1) zero_le_one
  refine lt_of_le_of_lt hl ?_
  rw [MeasureTheory.hausdorffMeasure_real]
  refine ENNReal.mul_lt_top (by simp) ?_
  rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top

end Sol

/-- The inverse of an injective continuous map on `[0, L]` is continuous on the image. -/
theorem continuousOn_invOnIcc {f : ℝ → ℂ} {L : ℝ} (hc : ContinuousOn f (Icc 0 L))
    (hinj : Set.InjOn f (Icc 0 L)) :
    ContinuousOn (fun z => Classical.epsilon fun s => s ∈ Icc 0 L ∧ f s = z) (f '' Icc 0 L) := by
  have hemb := (hc.domRestrict.isClosedEmbedding hinj.injective).isEmbedding
  set ι : ℂ → ℝ := fun z => Classical.epsilon fun s => s ∈ Icc 0 L ∧ f s = z with hι
  have hspec : ∀ z ∈ f '' Icc 0 L, ι z ∈ Icc 0 L ∧ f (ι z) = z := by
    rintro z ⟨s, hs, rfl⟩
    exact Classical.epsilon_spec (p := fun s' => s' ∈ Icc 0 L ∧ f s' = f s) ⟨s, hs, rfl⟩
  let g : (f '' Icc 0 L) → Icc 0 L := fun w => ⟨ι w.1, (hspec w.1 w.2).1⟩
  have hcomp : Continuous ((Set.restrict (Icc 0 L) f) ∘ g) := by
    have : (Set.restrict (Icc 0 L) f) ∘ g = fun w => w.1 := funext fun w => (hspec w.1 w.2).2
    rw [this]; exact continuous_subtype_val
  have hg : Continuous g := hemb.continuous_iff.mpr hcomp
  exact continuousOn_iff_continuous_restrict.mpr (continuous_subtype_val.comp hg)

end ArcCert

end CatalanCore.Uniform.Decay.Machine
