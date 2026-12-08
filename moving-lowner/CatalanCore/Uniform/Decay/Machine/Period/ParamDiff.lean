module

public import CatalanCore.Uniform.Decay.Machine.Eval.Assemble
public import CatalanCore.Uniform.Decay.Machine.Period.ParamBox
public import CatalanCore.Uniform.Decay.Machine.Period.TailFold
public import CatalanCore.Uniform.Decay.Machine.Period.ChartEndRows
public import CatalanCore.Uniform.Decay.Machine.Period.ChartEndRay
public import CatalanCore.Uniform.Decay.Machine.Period.ChartEndRayF
public import CatalanCore.Uniform.Decay.Machine.Period.ChartEndLog
public import CatalanCore.Uniform.Decay.Machine.Period.ChartEndLogRayCheck
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXSmooth
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXRoot
public import CatalanCore.Uniform.Decay.Machine.Eval.Tube
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# G3: parameter dependence of the realisation integral (all proved; chartless, chord-ended and ray-ended last legs)

The general theorem behind `Period/Diff.realisation_integral_differentiableWithinAt`:
for an admitted route, `x ↦ (c.realisation x ch cls).integral c.form x d` is differentiable within the
parameter box. No `sorry` remains: the last leg of the route is split on `lt.tail` (`lastLeg_differentiableWithinAt`).
All names live in `ParamDiff` so that nothing clashes with the uncommitted `Period/LiftX.lean`, which this
file replaces.

Shape of the argument (one lemma per layer, nothing proved twice):

* §0 the box, smoothness of the datum (`cpt`, leg point and velocity).
* §A ONE implicit-function statement, jointly in the parameters (`root_section_open`), and its tube
  application over (x, t) (`tube_lift_branch`). `P_y ≠ 0` is supplied by the computed check `krawczykDisc`
  of the tube pieces (`krawczykDisc_data`), exposed by `trackLeg_krawczyk` and `tube_lift_simple_root`.
* §B calculus along the tube: `XSmooth` families, differentiation under the primitive, the leg lift
  (`leg_tube_smooth`), the integrand (`leg_density_xsmooth`) and the leg integral.
* §C the end part (a chart at a singular last end): finite part analytic in `x`, from the G1 theory.
* §D the route: identification of `realisation` with the concrete family (`route_tube_families`), induction
  over the legs (`routeSum_differentiableWithinAt`), and the assembly
  (`realisation_integral_differentiableWithinAt_core`).
-/
/-! # Infrastructure copied out of the uncommitted `LiftX` (proved there; archived with it) -/
namespace CatalanCore.Uniform.Decay.Machine

open Filter Topology Set MeasureTheory
open scoped Interval

attribute [local irreducible] CurvePoly.eval



/-! ## Part C: the tube application -/

section Tube

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Machine.Eval

theorem continuousOn_of_closed_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (L : List (Set X)) (hcl : ∀ t ∈ L, IsClosed t) (hf : ∀ t ∈ L, ContinuousOn f t)
    {s : Set X} (hs : ∀ x ∈ s, ∃ t ∈ L, x ∈ t) : ContinuousOn f s := by
  have hclosed : ∀ L : List (Set X), (∀ t ∈ L, IsClosed t) → IsClosed {x | ∃ t ∈ L, x ∈ t} := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons t L ih =>
      intro h
      have : {x | ∃ u ∈ t :: L, x ∈ u} = t ∪ {x | ∃ u ∈ L, x ∈ u} := by
        ext x; simp [or_and_right, exists_or]
      rw [this]
      exact (h t (List.mem_cons_self ..)).union (ih fun u hu => h u (List.mem_cons_of_mem _ hu))
  have hmain : ∀ L : List (Set X), (∀ t ∈ L, IsClosed t) → (∀ t ∈ L, ContinuousOn f t) →
      ContinuousOn f {x | ∃ t ∈ L, x ∈ t} := by
    intro L
    induction L with
    | nil => intro _ _; simp [continuousOn_empty]
    | cons t L ih =>
      intro h1 h2
      have : {x | ∃ u ∈ t :: L, x ∈ u} = t ∪ {x | ∃ u ∈ L, x ∈ u} := by
        ext x; simp [or_and_right, exists_or]
      rw [this]
      exact (h2 t (List.mem_cons_self ..)).union_of_isClosed
        (ih (fun u hu => h1 u (List.mem_cons_of_mem _ hu)) (fun u hu => h2 u (List.mem_cons_of_mem _ hu)))
        (h1 t (List.mem_cons_self ..)) (hclosed L fun u hu => h1 u (List.mem_cons_of_mem _ hu))
  exact (hmain L hcl hf).mono fun x hx => hs x hx

theorem continuous_phi_param {n : ℕ} (P : CurvePoly n) (l : LegSpec n) (yy : ℂ) :
    Continuous (fun p : (Fin n → ℝ) × ℝ => P.eval p.1 ((l.at p.1).point p.2) yy) := by
  have h1 : Continuous (fun p : (Fin n → ℝ) × ℝ => ((p.1, (l.at p.1).point p.2), yy)) :=
    (continuous_fst.prodMk (l.contDiff_point (m := 0)).continuous).prodMk continuous_const
  have h2 : Continuous (fun q : ((Fin n → ℝ) × ℂ) × ℂ => P.eval q.1.1 q.1.2 q.2) :=
    (P.contDiff_eval_xzy (m := 0)).continuous
  exact Continuous.comp' h2 h1

/-- One piece: the lift is continuous in `(x, s)` over box x piece (Krawczyk error bound). -/
theorem tube_piece_continuousOn {n S : ℕ} (hS : 0 < S) {P : CurvePoly n} {xs : Fin n → FBall}
    {l : LegSpec n} {tubes : List TubePiece} {a b : ℚ} {pc : TubePiece} (hpc : pc ∈ tubes)
    (hK : krawczykDisc S P xs (l.pieceBall S xs pc.t₀ pc.t₁) pc.disc = true)
    {B : Set (Fin n → ℝ)} (hB : ∀ x ∈ B, ∀ j, (xs j).Contains S (x j)) (hBc : IsCompact B)
    {y : (Fin n → ℝ) → ℝ → ℂ} (hy : ∀ x ∈ B, TrackRes S P x l tubes a b (y x)) :
    ContinuousOn (fun p : (Fin n → ℝ) × ℝ => y p.1 p.2) (B ×ˢ Set.Icc (pc.t₀ : ℝ) pc.t₁) := by
  obtain ⟨C, hC⟩ := krawczykDisc_data hS hK
  have hsub : ∀ x ∈ B, ∀ t ∈ Set.Icc (pc.t₀ : ℝ) pc.t₁, t ∈ Set.Icc (a : ℝ) b := by
    intro x hx t ht
    have h := (hy x hx).2.2.2.1 pc hpc
    exact ⟨le_trans (by exact_mod_cast h.1) ht.1, le_trans ht.2 (by exact_mod_cast h.2.2)⟩
  have hroot : ∀ x ∈ B, ∀ t ∈ Set.Icc (a : ℝ) b,
      P.eval x ((l.at x).point t) (y x t) = 0 := fun x hx t ht => ((hy x hx).2.1 t ht).2
  refine root_continuousOn
    (F := fun p yy => P.eval p.1 ((l.at p.1).point p.2) yy)
    (P := fun yy => pc.disc.Contains S yy) (C := C) (fun yy => (continuous_phi_param P l yy).continuousOn)
    ?_ ?_ ?_
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact hroot x hx t (hsub x hx t ht)
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ((hy x hx).2.2.1 pc hpc t ht).1
  · rintro ⟨x, t⟩ ⟨hx, ht⟩ yy hyy
    have hxs : ∀ j, (xs j).Contains S (x j) := hB x hx
    have hZ := l.pieceBall_sound hS hxs pc.t₀ pc.t₁ ht
    obtain ⟨r0, hr0D, hr00, hu, -, hbd⟩ := hC hxs hZ
    have hdisc := (hy x hx).2.2.1 pc hpc t ht
    have hyr : y x t = r0 := hu _ hdisc.1 (hroot x hx t (hsub x hx t ht))
    have := hbd yy hyy
    rw [← hyr] at this
    exact this

/-- The simple root at every point of box x leg (from the Krawczyk data of the covering piece). -/
theorem tube_simple_root {n S : ℕ} (hS : 0 < S) {P : CurvePoly n} {xs : Fin n → FBall}
    {l : LegSpec n} {tubes : List TubePiece} {a b : ℚ}
    (hK : ∀ pc ∈ tubes, krawczykDisc S P xs (l.pieceBall S xs pc.t₀ pc.t₁) pc.disc = true)
    {B : Set (Fin n → ℝ)} (hB : ∀ x ∈ B, ∀ j, (xs j).Contains S (x j)) (hBc : IsCompact B)
    {y : (Fin n → ℝ) → ℝ → ℂ} (hy : ∀ x ∈ B, TrackRes S P x l tubes a b (y x))
    {x : Fin n → ℝ} (hx : x ∈ B) {t : ℝ} (ht : t ∈ Set.Icc (a : ℝ) b) :
    P.eval x ((l.at x).point t) (y x t) = 0 ∧
      (P.pder .y).eval x ((l.at x).point t) (y x t) ≠ 0 := by
  have hroot : P.eval x ((l.at x).point t) (y x t) = 0 := ((hy x hx).2.1 t ht).2
  refine ⟨hroot, ?_⟩
  obtain ⟨pc, hpc, hpt⟩ := (hy x hx).2.2.2.2.1 t ht
  obtain ⟨C, hC⟩ := krawczykDisc_data hS (hK pc hpc)
  have hxs : ∀ j, (xs j).Contains S (x j) := hB x hx
  have hZ := l.pieceBall_sound hS hxs pc.t₀ pc.t₁ hpt
  obtain ⟨r0, -, -, -, hsimple, -⟩ := hC hxs hZ
  exact hsimple _ ((hy x hx).2.2.1 pc hpc t hpt).1 hroot

/-- Facts the tube check gives along the lift, uniformly in the parameter box: continuity in `(x, s)`
and the simple root (`P_y ≠ 0`, from the Krawczyk contraction of `RootCover.check`). -/
theorem tube_section_facts {n S : ℕ} (hS : 0 < S) {P : CurvePoly n} {xs : Fin n → FBall}
    {l : LegSpec n} {tubes : List TubePiece} {a b : ℚ}
    (hK : ∀ pc ∈ tubes, krawczykDisc S P xs (l.pieceBall S xs pc.t₀ pc.t₁) pc.disc = true)
    {B : Set (Fin n → ℝ)} (hB : ∀ x ∈ B, ∀ j, (xs j).Contains S (x j)) (hBc : IsCompact B)
    {y : (Fin n → ℝ) → ℝ → ℂ} (hy : ∀ x ∈ B, TrackRes S P x l tubes a b (y x)) :
    ContinuousOn (fun p : (Fin n → ℝ) × ℝ => y p.1 p.2) (B ×ˢ Set.Icc (a : ℝ) b) ∧
    ∀ p ∈ B ×ˢ Set.Icc (a : ℝ) b,
      P.eval p.1 ((l.at p.1).point p.2) (y p.1 p.2) = 0 ∧
      (P.pder .y).eval p.1 ((l.at p.1).point p.2) (y p.1 p.2) ≠ 0 := by
  refine ⟨?_, fun p hp => tube_simple_root hS hK hB hBc hy hp.1 hp.2⟩
  refine continuousOn_of_closed_cover (tubes.map fun pc => B ×ˢ Set.Icc (pc.t₀ : ℝ) pc.t₁)
    ?_ ?_ ?_
  · intro t ht
    obtain ⟨pc, -, rfl⟩ := List.mem_map.1 ht
    exact ((hBc).isClosed).prod isClosed_Icc
  · intro t ht
    obtain ⟨pc, hpc, rfl⟩ := List.mem_map.1 ht
    exact tube_piece_continuousOn hS hpc (hK pc hpc) hB hBc hy
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨pc, hpc, hpt⟩ := (hy x hx).2.2.2.2.1 t ht
    exact ⟨_, List.mem_map.2 ⟨pc, hpc, rfl⟩, hx, hpt⟩

/-- An open neighbourhood of box x leg on which the lift extends to a `C^1` branch of the curve with
`P_y ≠ 0` (parameters `p = (x, s)`). -/
theorem lift_branch_exists {n S : ℕ} (hS : 0 < S) {P : CurvePoly n} {xs : Fin n → FBall}
    {l : LegSpec n} {tubes : List TubePiece} {a b : ℚ}
    (hK : ∀ pc ∈ tubes, krawczykDisc S P xs (l.pieceBall S xs pc.t₀ pc.t₁) pc.disc = true)
    {B : Set (Fin n → ℝ)} (hB : ∀ x ∈ B, ∀ j, (xs j).Contains S (x j)) (hBc : IsCompact B)
    {y : (Fin n → ℝ) → ℝ → ℂ} (hy : ∀ x ∈ B, TrackRes S P x l tubes a b (y x)) :
    ∃ (W : Set ((Fin n → ℝ) × ℝ)) (Y : (Fin n → ℝ) × ℝ → ℂ), IsOpen W ∧
      B ×ˢ Set.Icc (a : ℝ) b ⊆ W ∧
      (∀ p ∈ B ×ˢ Set.Icc (a : ℝ) b, Y p = y p.1 p.2) ∧
      (∀ p ∈ W, P.eval p.1 ((l.at p.1).point p.2) (Y p) = 0 ∧
        (P.pder .y).eval p.1 ((l.at p.1).point p.2) (Y p) ≠ 0) ∧ ContDiffOn ℝ 1 Y W := by
  obtain ⟨hcont, hfacts⟩ := tube_section_facts hS hK hB hBc hy
  have hM : IsCompact (B ×ˢ Set.Icc (a : ℝ) b) :=
    (hBc).prod isCompact_Icc
  have hmap : ContDiff ℝ 1 (fun q : ((Fin n → ℝ) × ℝ) × ℂ => ((q.1.1, (l.at q.1.1).point q.1.2), q.2)) :=
    (((contDiff_fst.fst).prodMk (l.contDiff_point.comp contDiff_fst)).prodMk contDiff_snd)
  refine stable_root_section (fun q => P.eval q.1.1 ((l.at q.1.1).point q.1.2) q.2)
    (fun q => (P.pder .y).eval q.1.1 ((l.at q.1.1).point q.1.2) q.2)
    ((P.contDiff_eval_xzy (m := 1)).comp hmap) (((P.pder .y).contDiff_eval_xzy (m := 0)).continuous.comp
      hmap.continuous) (fun q => P.hasDerivAt_eval_y q.1.1 ((l.at q.1.1).point q.1.2) q.2) hM hcont
    (fun p hp => (hfacts p hp).1) (fun p hp => (hfacts p hp).2)

end Tube

/-! ## Part D: the `x`-smooth calculus and differentiation under the primitive -/

section XSmoothCalc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family `g s x`, `s ∈ [a, b]`, `x ∈ U` (open), differentiable in `x` with the derivative jointly
continuous in `(s, x)` (and `g` jointly continuous). -/
structure XSmooth (a b : ℝ) (U : Set E) (g : ℝ → E → ℂ) : Prop where
  cont : ContinuousOn (fun q : ℝ × E => g q.1 q.2) (Set.Icc a b ×ˢ U)
  diff : ∀ s ∈ Set.Icc a b, ∀ x ∈ U, DifferentiableAt ℝ (g s) x
  cont_d : ContinuousOn (fun q : ℝ × E => fderiv ℝ (g q.1) q.2) (Set.Icc a b ×ˢ U)

theorem XSmooth.add {a b : ℝ} {U : Set E} {g₁ g₂ : ℝ → E → ℂ} (h₁ : XSmooth a b U g₁)
    (h₂ : XSmooth a b U g₂) : XSmooth a b U (fun s x => g₁ s x + g₂ s x) where
  cont := h₁.cont.add h₂.cont
  diff s hs x hx := (h₁.diff s hs x hx).add (h₂.diff s hs x hx)
  cont_d := (h₁.cont_d.add h₂.cont_d).congr fun q hq =>
    (fderiv_fun_add (h₁.diff q.1 hq.1 q.2 hq.2) (h₂.diff q.1 hq.1 q.2 hq.2))

theorem XSmooth.mul {a b : ℝ} {U : Set E} {g₁ g₂ : ℝ → E → ℂ} (h₁ : XSmooth a b U g₁)
    (h₂ : XSmooth a b U g₂) : XSmooth a b U (fun s x => g₁ s x * g₂ s x) where
  cont := h₁.cont.mul h₂.cont
  diff s hs x hx := (h₁.diff s hs x hx).mul (h₂.diff s hs x hx)
  cont_d := ((h₁.cont.smul h₂.cont_d).add (h₂.cont.smul h₁.cont_d)).congr fun q hq =>
    (fderiv_fun_mul (h₁.diff q.1 hq.1 q.2 hq.2) (h₂.diff q.1 hq.1 q.2 hq.2))

/-- A function of `x` alone. -/
theorem XSmooth.of_x {a b : ℝ} {U : Set E} {K : E → ℂ} (hK : ContDiff ℝ 1 K) :
    XSmooth a b U (fun _ x => K x) where
  cont := (hK.continuous.comp continuous_snd).continuousOn
  diff s hs x hx := (hK.differentiable one_ne_zero) x
  cont_d := ((hK.continuous_fderiv one_ne_zero).comp continuous_snd).continuousOn

theorem XSmooth.of_contDiffOn {a b : ℝ} {U : Set E} {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (hsub : Set.Icc a b ×ˢ U ⊆ Ω) {G : ℝ → E → ℂ}
    (hG : ContDiffOn ℝ 1 (fun q : ℝ × E => G q.1 q.2) Ω) : XSmooth a b U G where
  cont := hG.continuousOn.mono hsub
  diff s hs x hx := by
    have h1 : DifferentiableAt ℝ (fun q : ℝ × E => G q.1 q.2) (s, x) :=
      (hG.contDiffAt (hΩ.mem_nhds (hsub ⟨hs, hx⟩))).differentiableAt one_ne_zero
    exact h1.comp x (differentiableAt_const s |>.prodMk differentiableAt_id)
  cont_d := by
    have h1 : ContinuousOn (fun q : ℝ × E => fderiv ℝ (fun q' : ℝ × E => G q'.1 q'.2) q) Ω :=
      hG.continuousOn_fderiv_of_isOpen hΩ le_rfl
    refine ((h1.mono hsub).clm_comp (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))).congr
      fun q hq => ?_
    have h2 : DifferentiableAt ℝ (fun q : ℝ × E => G q.1 q.2) (q.1, q.2) :=
      (hG.contDiffAt (hΩ.mem_nhds (hsub hq))).differentiableAt one_ne_zero
    exact ((h2.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).fderiv)

/-- A parametric primitive is jointly continuous. -/
theorem continuousOn_primitive {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {a b : ℝ} (hab : a ≤ b) {U : Set E} (G : ℝ → E → V)
    (hG : ContinuousOn (fun q : ℝ × E => G q.1 q.2) (Set.Icc a b ×ˢ U)) :
    ContinuousOn (fun q : ℝ × E => ∫ s in a..q.1, G s q.2) (Set.Icc a b ×ˢ U) := by
  let f : U → ℝ → V := fun x s => G (Set.projIcc a b hab s) x.1
  have hf : Continuous f.uncurry := by
    have h1 : Continuous (fun p : U × ℝ => (((Set.projIcc a b hab p.2 : Set.Icc a b) : ℝ), (p.1 : E))) :=
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp continuous_fst))
    exact hG.comp_continuous h1 (fun p => ⟨(Set.projIcc a b hab p.2).2, p.1.2⟩)
  have hP := intervalIntegral.continuous_parametric_primitive_of_continuous (μ := MeasureTheory.volume)
    (a₀ := a) hf
  rw [continuousOn_iff_continuous_restrict]
  have h2 : Continuous (fun q : ↥(Set.Icc a b ×ˢ U) => ((⟨q.1.2, q.2.2⟩ : U), q.1.1)) :=
    ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun q : ↥(Set.Icc a b ×ˢ U) => q.2.2)).prodMk
      (continuous_fst.comp continuous_subtype_val)
  refine (hP.comp h2).congr fun q => ?_
  obtain ⟨⟨t, x⟩, ⟨ht, hx⟩⟩ := q
  simp only [Function.comp, Set.restrict_apply, f]
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hs' : s ∈ Set.Icc a b := by
    rw [Set.uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  simp [Set.projIcc_of_mem hab hs']

end XSmoothCalc

section XPrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Differentiation under the primitive: the derivative is the primitive of the derivatives. -/
theorem hasFDerivAt_primitive {a b : ℝ} {U : Set E} (hU : IsOpen U) {g : ℝ → E → ℂ}
    (h : XSmooth a b U g) {t : ℝ} (ht : t ∈ Set.Icc a b) {x₀ : E} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x => ∫ s in a..t, g s x) (∫ s in a..t, fderiv ℝ (g s) x₀) x₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  set K : Set (ℝ × E) := Set.Icc a b ×ˢ Metric.closedBall x₀ (ε / 2) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKsub : K ⊆ Set.Icc a b ×ˢ U := fun q hq =>
    ⟨hq.1, hball (by
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.1 hq.2) (by linarith))⟩
  obtain ⟨L, hL⟩ := hKc.exists_bound_of_continuousOn (h.cont_d.mono hKsub)
  have hsubI : ∀ s ∈ Set.uIoc a t, s ∈ Set.Icc a b := by
    intro s hs
    rw [Set.uIoc_of_le ht.1] at hs
    exact ⟨hs.1.le, hs.2.trans ht.2⟩
  have hcs : ∀ x ∈ U, ContinuousOn (fun s => g s x) (Set.Icc a b) := fun x hx =>
    h.cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hx⟩)
  have hball2 : Metric.ball x₀ (ε / 2) ∈ nhds x₀ := Metric.ball_mem_nhds _ (by positivity)
  have hlip : ∀ s ∈ Set.Icc a b,
      LipschitzOnWith (Real.nnabs L) (fun x => g s x) (Metric.ball x₀ (ε / 2)) := by
    intro s hs
    refine (convex_ball x₀ (ε / 2)).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun x => fderiv ℝ (g s) x) (fun x hx => ?_) (fun x hx => ?_)
    · have hxU : x ∈ U := hball (by
        rw [Metric.mem_ball] at hx ⊢
        linarith)
      exact ((h.diff s hs x hxU).hasFDerivAt).hasFDerivWithinAt
    · have hq : (s, x) ∈ K := ⟨hs, Metric.ball_subset_closedBall hx⟩
      have := hL (s, x) hq
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs]
      exact this.trans (le_abs_self L)
  have key := hasFDerivAt_integral_of_dominated_loc_of_lip_interval
    (μ := MeasureTheory.volume) (F := fun x s => g s x) (F' := fun s => fderiv ℝ (g s) x₀)
    (a := a) (b := t) (bound := fun _ => L) hball2 ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2
  · filter_upwards [hU.mem_nhds hx₀] with x hx
    exact ((hcs x hx).mono hsubI).aestronglyMeasurable measurableSet_uIoc
  · exact ((hcs x₀ hx₀).mono (by
      rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
  · have : ContinuousOn (fun s => fderiv ℝ (g s) x₀) (Set.Icc a b) :=
      h.cont_d.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hx₀⟩)
    exact (this.mono hsubI).aestronglyMeasurable measurableSet_uIoc
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun s hs => ?_)
    exact hlip s (hsubI s hs)
  · exact intervalIntegrable_const
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun s hs => ?_)
    exact (h.diff s (hsubI s hs) x₀ hx₀).hasFDerivAt

theorem XSmooth.primitive {a b : ℝ} (hab : a ≤ b) {U : Set E} (hU : IsOpen U) {g : ℝ → E → ℂ}
    (h : XSmooth a b U g) : XSmooth a b U (fun t x => ∫ s in a..t, g s x) where
  cont := continuousOn_primitive hab g h.cont
  diff t ht x hx := (hasFDerivAt_primitive hU h ht hx).differentiableAt
  cont_d := by
    have := continuousOn_primitive (V := E →L[ℝ] ℂ) hab (fun s x => fderiv ℝ (g s) x) h.cont_d
    refine this.congr fun q hq => ?_
    exact (hasFDerivAt_primitive hU h hq.1 hq.2).fderiv

end XPrimitive

/-! ## G3 additions to the `XSmooth` calculus -/

section XCalcG3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem XSmooth.mono {a b : ℝ} {U V : Set E} {g : ℝ → E → ℂ} (h : XSmooth a b U g) (hV : V ⊆ U) :
    XSmooth a b V g where
  cont := h.cont.mono (Set.prod_mono subset_rfl hV)
  diff s hs x hx := h.diff s hs x (hV hx)
  cont_d := h.cont_d.mono (Set.prod_mono subset_rfl hV)

/-- A function of `x` alone, `C¹` on an open `U`. -/
theorem XSmooth.of_x_on {a b : ℝ} {U : Set E} (hU : IsOpen U) {K : E → ℂ} (hK : ContDiffOn ℝ 1 K U) :
    XSmooth a b U (fun _ x => K x) where
  cont := hK.continuousOn.comp continuous_snd.continuousOn (fun q hq => hq.2)
  diff s hs x hx := ((hK.differentiableOn one_ne_zero) x hx).differentiableAt (hU.mem_nhds hx)
  cont_d := (hK.continuousOn_fderiv_of_isOpen hU le_rfl).comp continuous_snd.continuousOn
    (fun q hq => hq.2)

/-- The inverse of a non-vanishing smooth family. -/
theorem XSmooth.inv {a b : ℝ} {U : Set E} {g : ℝ → E → ℂ} (h : XSmooth a b U g)
    (hne : ∀ s ∈ Set.Icc a b, ∀ x ∈ U, g s x ≠ 0) : XSmooth a b U (fun s x => (g s x)⁻¹) where
  cont := h.cont.inv₀ (fun q hq => hne q.1 hq.1 q.2 hq.2)
  diff s hs x hx := (h.diff s hs x hx).inv (hne s hs x hx)
  cont_d := by
    have hfd : ∀ q ∈ Set.Icc a b ×ˢ U, fderiv ℝ (fun x => (g q.1 x)⁻¹) q.2 =
        (-(g q.1 q.2 ^ 2)⁻¹) • fderiv ℝ (g q.1) q.2 := by
      intro q hq
      have hg := (h.diff q.1 hq.1 q.2 hq.2).hasFDerivAt
      have hi := ((hasFDerivAt_inv (hne q.1 hq.1 q.2 hq.2)).restrictScalars ℝ).comp q.2 hg
      refine hi.fderiv.trans ?_
      ext v
      simp [mul_comm]
    have hc : ContinuousOn (fun q : ℝ × E => (-(g q.1 q.2 ^ 2)⁻¹) • fderiv ℝ (g q.1) q.2)
        (Set.Icc a b ×ˢ U) := by
      have hs : ContinuousOn (fun q : ℝ × E => -(g q.1 q.2 ^ 2)⁻¹) (Set.Icc a b ×ˢ U) :=
        ((h.cont.pow 2).inv₀ (fun q hq => pow_ne_zero 2 (hne q.1 hq.1 q.2 hq.2))).neg
      exact hs.smul h.cont_d
    exact hc.congr hfd

theorem XSmooth.div {a b : ℝ} {U : Set E} {g₁ g₂ : ℝ → E → ℂ} (h₁ : XSmooth a b U g₁)
    (h₂ : XSmooth a b U g₂) (hne : ∀ s ∈ Set.Icc a b, ∀ x ∈ U, g₂ s x ≠ 0) :
    XSmooth a b U (fun s x => g₁ s x / g₂ s x) := by
  have := h₁.mul (h₂.inv hne)
  simpa [div_eq_mul_inv] using this

/-- A slice at a fixed `s` of an `XSmooth` family is `C¹` on `U`. -/
theorem XSmooth.contDiffOn_slice {a b : ℝ} {U : Set E} (hU : IsOpen U) {g : ℝ → E → ℂ}
    (h : XSmooth a b U g) {s : ℝ} (hs : s ∈ Set.Icc a b) : ContDiffOn ℝ 1 (g s) U := by
  have h1 : ContDiffOn ℝ (0 + 1) (g s) U := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (h.diff s hs x hx).differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    rw [contDiffOn_zero]
    exact h.cont_d.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨hs, hx⟩)
  simpa using h1

/-- A non-vanishing condition on a compact set persists on an open neighbourhood. -/
theorem XSmooth.nonvanishing_nhds {a b : ℝ} {U : Set E} (hU : IsOpen U) {g : ℝ → E → ℂ}
    (h : XSmooth a b U g) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    (hne : ∀ x ∈ K, ∀ s ∈ Set.Icc a b, g s x ≠ 0) :
    ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ ∀ x ∈ V, ∀ s ∈ Set.Icc a b, g s x ≠ 0 := by
  let f : E × Set.Icc a b → ℂ := fun p => g p.2.1 p.1
  have hcont : ContinuousOn f (U ×ˢ Set.univ) := by
    have h1 : ContinuousOn (fun p : E × Set.Icc a b => ((p.2.1 : ℝ), p.1)) (U ×ˢ Set.univ) :=
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst).continuousOn
    exact h.cont.comp h1 (fun p hp => ⟨p.2.2, hp.1⟩)
  have hO : IsOpen ((U ×ˢ Set.univ) ∩ f ⁻¹' {0}ᶜ) :=
    hcont.isOpen_inter_preimage (hU.prod isOpen_univ) isOpen_compl_singleton
  have hsub : K ×ˢ (Set.univ : Set (Set.Icc a b)) ⊆ (U ×ˢ Set.univ) ∩ f ⁻¹' {0}ᶜ := by
    rintro ⟨x, s⟩ ⟨hx, -⟩
    exact ⟨⟨hKU hx, trivial⟩, hne x hx s.1 s.2⟩
  obtain ⟨V, T, hVo, hTo, hKV, hUT, hVT⟩ := generalized_tube_lemma hK isCompact_univ hO hsub
  refine ⟨V ∩ U, hVo.inter hU, fun x hx => ⟨hKV hx, hKU hx⟩, Set.inter_subset_right, ?_⟩
  intro x hx s hs
  exact (hVT (show (x, (⟨s, hs⟩ : Set.Icc a b)) ∈ V ×ˢ T from ⟨hx.1, hUT (Set.mem_univ _)⟩)).2

end XCalcG3

/-! ## Part F: the final theorems -/

section Main

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Machine.Eval

variable {n : ℕ}

set_option maxHeartbeats 1600000 in
theorem contDiff_pointMap {n : ℕ} (l : LegSpec n) :
    ContDiff ℝ 1 (fun q : ℝ × (Fin n → ℝ) => ((q.2, (l.at q.2).point q.1) : (Fin n → ℝ) × ℂ)) := by
  have hsw : ContDiff ℝ 1 (fun q : ℝ × (Fin n → ℝ) => ((q.2, q.1) : (Fin n → ℝ) × ℝ)) :=
    ContDiff.prodMk contDiff_snd contDiff_fst
  have hp : ContDiff ℝ 1 (fun w : (Fin n → ℝ) × ℝ => (l.at w.1).point w.2) := l.contDiff_point (m := 1)
  have h1 : ContDiff ℝ 1 (fun q : ℝ × (Fin n → ℝ) => (l.at q.2).point q.1) := hp.comp hsw
  exact ContDiff.prodMk contDiff_snd h1

/-- `F'(t; x)`: the start constant plus the integral of `F'' dz` along the leg (tube part). -/
noncomputable def liftFp (R : CurveFun n) (l : LegSpec n) (Y : ℝ → (Fin n → ℝ) → ℂ)
    (K1 : (Fin n → ℝ) → ℂ) (a t : ℝ) (x : Fin n → ℝ) : ℂ :=
  K1 x + ∫ s in a..t, R.value x ((l.at x).point s) (Y s x) * (l.at x).velocity

/-- `F(t; x)`: the start constant plus the integral of `F' dz` along the leg (tube part). -/
noncomputable def liftF (R : CurveFun n) (l : LegSpec n) (Y : ℝ → (Fin n → ℝ) → ℂ)
    (K1 K0 : (Fin n → ℝ) → ℂ) (a t : ℝ) (x : Fin n → ℝ) : ℂ :=
  K0 x + ∫ s in a..t, liftFp R l Y K1 a s x * (l.at x).velocity

/-- The denominator of `F''` is nonzero along the lift over the box, from the computed ball check. -/
theorem tube_den_ne_zero {n S : ℕ} (hS : 0 < S) {P : CurvePoly n} {R : CurveFun n} {xs : Fin n → FBall}
    {l : LegSpec n} {tubes : List TubePiece} {a b : ℚ}
    (hR : piecesDenOk S R xs l tubes = true)
    {B : Set (Fin n → ℝ)} (hB : ∀ x ∈ B, ∀ j, (xs j).Contains S (x j)) (hBc : IsCompact B)
    {y : (Fin n → ℝ) → ℝ → ℂ} (hy : ∀ x ∈ B, TrackRes S P x l tubes a b (y x))
    {x : Fin n → ℝ} (hx : x ∈ B) {t : ℝ} (ht : t ∈ Set.Icc (a : ℝ) b) :
    R.den.eval x ((l.at x).point t) (y x t) ≠ 0 := by
  obtain ⟨pc, hpc, hpt⟩ := (hy x hx).2.2.2.2.1 t ht
  exact piecesDenOk_sound hS (hB x hx) hR
    (fun pc hpc t ht => ((hy x hx).2.2.1 pc hpc t ht).1) pc hpc t hpt

set_option maxHeartbeats 1600000 in
theorem lift_x_smooth {n S : ℕ} (hS : 0 < S) {P : CurvePoly n} {R : CurveFun n} {xs : Fin n → FBall}
    {l : LegSpec n} {tubes : List TubePiece} {a b : ℚ} (hab : a ≤ b)
    (hK : ∀ pc ∈ tubes, krawczykDisc S P xs (l.pieceBall S xs pc.t₀ pc.t₁) pc.disc = true)
    (hR : piecesDenOk S R xs l tubes = true)
    {B : Set (Fin n → ℝ)} (hB : ∀ x ∈ B, ∀ j, (xs j).Contains S (x j)) (hBc : IsCompact B)
    {y : (Fin n → ℝ) → ℝ → ℂ} (hy : ∀ x ∈ B, TrackRes S P x l tubes a b (y x))
    {U' : Set (Fin n → ℝ)} (hU' : IsOpen U') (hBU' : B ⊆ U')
    {K1 K0 : (Fin n → ℝ) → ℂ} (hK1 : ContDiffOn ℝ 1 K1 U') (hK0 : ContDiffOn ℝ 1 K0 U') :
    ∃ (U : Set (Fin n → ℝ)) (Y : ℝ → (Fin n → ℝ) → ℂ), IsOpen U ∧ B ⊆ U ∧ U ⊆ U' ∧
      (∀ x ∈ B, ∀ t ∈ Set.Icc (a : ℝ) b, Y t x = y x t) ∧
      (∀ x ∈ U, ∀ t ∈ Set.Icc (a : ℝ) b,
        P.eval x ((l.at x).point t) (Y t x) = 0 ∧
        (P.pder .y).eval x ((l.at x).point t) (Y t x) ≠ 0 ∧
        R.den.eval x ((l.at x).point t) (Y t x) ≠ 0) ∧
      XSmooth (a : ℝ) b U Y ∧ XSmooth (a : ℝ) b U (liftFp R l Y K1 a) ∧
      XSmooth (a : ℝ) b U (liftF R l Y K1 K0 a) := by
  obtain ⟨W, Y0, hWo, hMW, hY0, hroot0, hC1⟩ := lift_branch_exists hS hK hB hBc hy
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  -- the denominator stays away from zero near the graph
  have hdenc : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => R.den.eval p.1 ((l.at p.1).point p.2) (Y0 p)) W := by
    have h1 : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => (((p.1, (l.at p.1).point p.2) : (Fin n → ℝ) × ℂ), Y0 p)) W :=
      ((continuous_fst.prodMk (l.contDiff_point (m := 0)).continuous).continuousOn).prodMk hC1.continuousOn
    exact (R.den.contDiff_eval_xzy (m := 0)).continuous.comp_continuousOn h1
  set W' : Set ((Fin n → ℝ) × ℝ) :=
    W ∩ (fun p : (Fin n → ℝ) × ℝ => R.den.eval p.1 ((l.at p.1).point p.2) (Y0 p)) ⁻¹' {0}ᶜ with hW'
  have hW'o : IsOpen W' := hdenc.isOpen_inter_preimage hWo isOpen_compl_singleton
  have hMW' : B ×ˢ Set.Icc (a : ℝ) b ⊆ W' := by
    rintro ⟨x, t⟩ hp
    refine ⟨hMW hp, ?_⟩
    show R.den.eval x ((l.at x).point t) (Y0 (x, t)) ≠ 0
    rw [hY0 (x, t) hp]
    exact tube_den_ne_zero hS hR hB hBc hy hp.1 hp.2
  obtain ⟨U₀, v, hU₀o, hvo, hXU₀, hIv, hUv⟩ := generalized_tube_lemma (hBc) isCompact_Icc hW'o hMW'
  set U : Set (Fin n → ℝ) := U₀ ∩ U' with hUdef
  have hUo : IsOpen U := hU₀o.inter hU'
  have hXU : B ⊆ U := fun x hx => ⟨hXU₀ hx, hBU' hx⟩
  have hUI : ∀ x ∈ U, ∀ t ∈ Set.Icc (a : ℝ) b, (x, t) ∈ W' := fun x hx t ht => hUv ⟨hx.1, hIv ht⟩
  -- the curried branch on `ℝ × E`
  set Ωs : Set (ℝ × (Fin n → ℝ)) := Prod.swap ⁻¹' W' with hΩs
  have hΩo : IsOpen Ωs := hW'o.preimage continuous_swap
  have hsubΩ : Set.Icc (a : ℝ) b ×ˢ U ⊆ Ωs := fun q hq => hUI q.2 hq.2 q.1 hq.1
  have hYc : ContDiffOn ℝ 1 (fun q : ℝ × (Fin n → ℝ) => Y0 (q.2, q.1)) Ωs :=
    (hC1.mono (Set.inter_subset_left : W' ⊆ W)).comp (contDiff_snd.prodMk contDiff_fst : ContDiff ℝ 1 (fun q : ℝ × (Fin n → ℝ) => (q.2, q.1))).contDiffOn (fun q hq => hq)
  -- the data along the branch
  have hmap : ContDiffOn ℝ 1 (fun q : ℝ × (Fin n → ℝ) =>
      (((q.2, (l.at q.2).point q.1) : (Fin n → ℝ) × ℂ), Y0 (q.2, q.1))) Ωs := by
    exact ContDiffOn.prodMk (contDiff_pointMap l).contDiffOn hYc
  have hden : ∀ q ∈ Ωs, R.den.eval q.2 ((l.at q.2).point q.1) (Y0 (q.2, q.1)) ≠ 0 := fun q hq => hq.2
  have hvalc : ContDiffOn ℝ 1 (fun q : ℝ × (Fin n → ℝ) =>
      R.value q.2 ((l.at q.2).point q.1) (Y0 (q.2, q.1)) * (l.at q.2).velocity) Ωs := by
    have hnum := (R.num.contDiff_eval_xzy (m := 1)).comp_contDiffOn hmap
    have hdd := (R.den.contDiff_eval_xzy (m := 1)).comp_contDiffOn hmap
    have hvel : ContDiffOn ℝ 1 (fun q : ℝ × (Fin n → ℝ) => (l.at q.2).velocity) Ωs :=
      (l.contDiff_velocity (m := 1)).comp contDiff_snd |>.contDiffOn
    have := (hnum.mul (hdd.inv hden)).mul hvel
    refine this.congr fun q hq => ?_
    simp [CurveFun.value, div_eq_mul_inv, Function.comp]
  have hvel : ContDiff ℝ 1 (fun x : Fin n → ℝ => (l.at x).velocity) := l.contDiff_velocity
  have hXY : XSmooth (a : ℝ) b U (fun t x => Y0 (x, t)) := XSmooth.of_contDiffOn hΩo hsubΩ hYc
  have hXG : XSmooth (a : ℝ) b U (fun t x =>
      R.value x ((l.at x).point t) (Y0 (x, t)) * (l.at x).velocity) :=
    XSmooth.of_contDiffOn hΩo hsubΩ hvalc
  have hXFp : XSmooth (a : ℝ) b U (liftFp R l (fun t x => Y0 (x, t)) K1 a) :=
    (XSmooth.of_x_on hUo (hK1.mono Set.inter_subset_right)).add (XSmooth.primitive hab' hUo hXG)
  have hXF : XSmooth (a : ℝ) b U (liftF R l (fun t x => Y0 (x, t)) K1 K0 a) :=
    (XSmooth.of_x_on hUo (hK0.mono Set.inter_subset_right)).add (XSmooth.primitive hab' hUo (hXFp.mul (XSmooth.of_x hvel)))
  refine ⟨U, fun t x => Y0 (x, t), hUo, hXU, Set.inter_subset_right, fun x hx t ht => hY0 (x, t) ⟨hx, ht⟩, ?_, hXY, hXFp, hXF⟩
  intro x hx t ht
  have h1 := hUI x hx t ht
  exact ⟨(hroot0 _ h1.1).1, (hroot0 _ h1.1).2, h1.2⟩

end Main


section XCalcG3b

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

theorem XSmooth.integral_differentiableAt {a b : ℝ} (hab : a ≤ b) {U : Set E} (hU : IsOpen U)
    {g : ℝ → E → ℂ} (h : XSmooth a b U g) {x₀ : E} (hx₀ : x₀ ∈ U) :
    DifferentiableAt ℝ (fun x => ∫ s in Set.Icc a b, g s x) x₀ := by
  have e : ∀ x, ∫ s in Set.Icc a b, g s x = ∫ s in a..b, g s x := fun x => by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]
  simp_rw [e]
  exact (hasFDerivAt_primitive hU h ⟨hab, le_rfl⟩ hx₀).differentiableAt

end XCalcG3b

end CatalanCore.Uniform.Decay.Machine

namespace CatalanCore.Uniform.Decay.Machine.ParamDiff

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormDifferential ClosedFormComplexExpr)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology Set MeasureTheory

/-! ## §0 The box and the datum -/


/-- The start constants of a class are smooth in the parameters (`ConstantSpec.value`: a closed form plus a
rational multiple of `π`). -/
theorem contDiff_startFprime {n : ℕ} (c : IntrinsicSolvedCurveData n) :
    ContDiff ℝ 1 (fun x : Fin n → ℝ => c.startFprime x) := by
  unfold IntrinsicSolvedCurveData.startFprime ConstantSpec.value
  exact (contDiff_cpt _).add contDiff_const

theorem contDiff_startF {n : ℕ} (c : IntrinsicSolvedCurveData n) :
    ContDiff ℝ 1 (fun x : Fin n → ℝ => c.startF x) := by
  unfold IntrinsicSolvedCurveData.startF ConstantSpec.value
  exact (contDiff_cpt _).add contDiff_const

/-- For a leg that is not a ray, the integration domain is `[0, 1]`. -/
theorem leg_domain_of_ne_ray (l : Leg) (h : l.shape ≠ LegShape.ray) : l.domain = Set.Icc 0 1 := by
  unfold Leg.domain
  rcases hs : l.shape with _ | _ | _
  · rfl
  · exact absurd hs h
  · rfl

/-! ## §A ONE implicit-function statement (jointly in the parameters) -/

section IFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- THE implicit-function statement (jointly in all parameters `p ∈ E`, which are `(x, t)` on a tube leg and
`(x, θ)` on a circle of a chart): a `C¹` map `Φ : E × ℂ → ℂ`, holomorphic in `y` with derivative `Py`,
and a continuous section `r` of simple roots over a COMPACT set `M` extend to an open neighbourhood `W` of `M`
as a `C¹` section of simple roots. Proof: Mathlib's bivariate implicit function theorem at each point of
the graph, local uniqueness, patching by compactness and the continuity of `r`. Replaces `LiftX`
`stable_root_section` (Parts A, about 330 lines). -/
theorem root_section_open (Φ Py : E × ℂ → ℂ) (hΦ : ContDiff ℝ 1 Φ) (hPy : Continuous Py)
    (hd : ∀ q : E × ℂ, HasDerivAt (fun y => Φ (q.1, y)) (Py q) q.2)
    {M : Set E} (hM : IsCompact M) {r : E → ℂ} (hr : ContinuousOn r M)
    (h0 : ∀ p ∈ M, Φ (p, r p) = 0) (hne : ∀ p ∈ M, Py (p, r p) ≠ 0) :
    ∃ (W : Set E) (r' : E → ℂ), IsOpen W ∧ M ⊆ W ∧ (∀ p ∈ M, r' p = r p) ∧
      (∀ p ∈ W, Φ (p, r' p) = 0 ∧ Py (p, r' p) ≠ 0) ∧ ContDiffOn ℝ 1 r' W := by
  exact stable_root_section Φ Py hΦ hPy hd hM hr h0 hne

end IFT

section Tube

variable {n : ℕ}

/-- The lift is jointly continuous in `(x, t)` over box × leg (Krawczyk error bound across pieces). -/
theorem tube_lift_continuousOn {S : ℕ} (hS : 0 < S) {P : CurvePoly n} {b : CertifiedParameters n}
    {l : LegSpec n} {tubes : List TubePiece} {a c : ℚ}
    (hK : ∀ pc ∈ tubes, krawczykDisc S P (b.toBalls S) (l.pieceBall S (b.toBalls S) pc.t₀ pc.t₁) pc.disc = true)
    {y : (Fin n → ℝ) → ℝ → ℂ} (hy : ∀ x, b.Mem x → TrackRes S P x l tubes a c (y x)) :
    ContinuousOn (fun p : (Fin n → ℝ) × ℝ => y p.1 p.2) (pbox b ×ˢ Set.Icc (a : ℝ) c) := by
  exact (tube_section_facts hS hK (fun x hx => CertifiedParameters.toBalls_contains hS hx)
    (pbox_isCompact b) hy).1

/-- The simple root along the lift, from the tube check: `P_y ≠ 0` at every point of box × leg. -/
theorem tube_lift_simple_root {S : ℕ} (hS : 0 < S) {P : CurvePoly n} {b : CertifiedParameters n}
    {l : LegSpec n} {tubes : List TubePiece} {a c : ℚ}
    (hK : ∀ pc ∈ tubes, krawczykDisc S P (b.toBalls S) (l.pieceBall S (b.toBalls S) pc.t₀ pc.t₁) pc.disc = true)
    {y : (Fin n → ℝ) → ℝ → ℂ} (hy : ∀ x, b.Mem x → TrackRes S P x l tubes a c (y x))
    {x : Fin n → ℝ} (hx : b.Mem x) {t : ℝ} (ht : t ∈ Set.Icc (a : ℝ) c) :
    P.eval x ((l.at x).point t) (y x t) = 0 ∧ (P.pder .y).eval x ((l.at x).point t) (y x t) ≠ 0 := by
  exact (tube_section_facts hS hK (fun x hx => CertifiedParameters.toBalls_contains hS hx)
    (pbox_isCompact b) hy).2 (x, t) ⟨hx, ht⟩

/-- (a) The lift `y(t; x)` of a tube-checked leg extends to a `C¹` branch `Y` of the curve on an OPEN
neighbourhood `W` of box × leg, with `P_y ≠ 0` on `W`. One application of `root_section_open` with
`p = (x, t)`, `Φ = P ∘ (x, z(t; x), y)` (smooth by `contDiff_leg_point` and `CurvePoly.contDiff_evalHat`),
`Py = (P.pder .y).eval`, `M = pbox b ×ˢ Icc a c` (compact), `r = y` (continuous by `tube_lift_continuousOn`,
simple by `tube_lift_simple_root`). Replaces `LiftX.lift_branch_exists`, `tube_section_facts`,
`tube_piece_continuousOn`, `tube_simple_root`. -/
theorem tube_lift_branch {S : ℕ} (hS : 0 < S) {P : CurvePoly n} {b : CertifiedParameters n}
    {l : LegSpec n} {tubes : List TubePiece} {a c : ℚ}
    (hK : ∀ pc ∈ tubes, krawczykDisc S P (b.toBalls S) (l.pieceBall S (b.toBalls S) pc.t₀ pc.t₁) pc.disc = true)
    {y : (Fin n → ℝ) → ℝ → ℂ} (hy : ∀ x, b.Mem x → TrackRes S P x l tubes a c (y x)) :
    ∃ (W : Set ((Fin n → ℝ) × ℝ)) (Y : (Fin n → ℝ) × ℝ → ℂ), IsOpen W ∧
      pbox b ×ˢ Set.Icc (a : ℝ) c ⊆ W ∧
      (∀ p ∈ pbox b ×ˢ Set.Icc (a : ℝ) c, Y p = y p.1 p.2) ∧
      (∀ p ∈ W, P.eval p.1 ((l.at p.1).point p.2) (Y p) = 0 ∧
        (P.pder .y).eval p.1 ((l.at p.1).point p.2) (Y p) ≠ 0) ∧ ContDiffOn ℝ 1 Y W := by
  exact lift_branch_exists hS hK (fun x hx => CertifiedParameters.toBalls_contains hS hx)
    (pbox_isCompact b) hy

end Tube

/-! ## §B Calculus along the tube: families smooth in `x`, differentiation under the primitive -/

-- The `XSmooth` calculus lives in `Machine` (above): `XSmooth.mono/of_x_on/inv/div/contDiffOn_slice/
-- nonvanishing_nhds/integral_differentiableAt`, `hasFDerivAt_primitive`, `XSmooth.primitive`.

section Leg

variable {n : ℕ}

/-- The sheet lift of a leg from the family of roots `Y` and the start constants `K1 = F'(0)`, `K0 = F(0)`:
the PRODUCTION lift `liftOf` (a `prim0` of the `F''` integrand, then of `F' dz`), as a function of `x`. -/
noncomputable def legLift (f : CurveForm n) (l : LegSpec n) (Y : ℝ → (Fin n → ℝ) → ℂ)
    (K1 K0 : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : SheetLift :=
  liftOf f x (l.at x) (fun t => Y t x) (K1 x) (K0 x)

/-- One tracked leg (chartless, or the last leg with a chart or ray tail: then the tube part is `[0, endT]`):
the facts the route check gives, with a family `y` of lifts over the box. -/
structure TubeLeg (S : ℕ) (f : CurveForm n) (b : CertifiedParameters n) (lt : LegTrack n)
    (y : (Fin n → ℝ) → ℝ → ℂ) : Prop where
  krawczyk : ∀ pc ∈ lt.pieces,
    krawczykDisc S f.poly (b.toBalls S) (lt.spec.pieceBall S (b.toBalls S) pc.t₀ pc.t₁) pc.disc = true
  den : piecesDenOk S f.secondDerivative (b.toBalls S) lt.spec lt.pieces = true
  shape : lt.tail = none → lt.spec.shape ≠ LegShape.ray
  nn : (0 : ℚ) ≤ lt.endT
  track : ∀ x, b.Mem x → TrackRes S f.poly x lt.spec lt.pieces 0 lt.endT (y x)

/-- (b), tube part: the lift of a tracked chartless leg, with `F'` and `F`, is `XSmooth` in `x` on an open
neighbourhood `U ⊆ U'` of the box, and agrees with the pointwise lift on the box. `y` and its extension `Y`
come from `tube_lift_branch`; `F'`, `F` are `prim0` of `y`-smooth integrands, so `XSmooth.primitive` applies
twice (the integrand `F'' dz` is `XSmooth.of_contDiffOn` of the quotient of two smooth evaluations, its
denominator non-vanishing on a neighbourhood by `piecesDenOk`). The start constants are `C¹` on `U'` (they are
the end values of the previous leg, or `contDiff_startFprime`/`contDiff_startF`). Replaces `LiftX.lift_x_smooth`
(and `XSmooth` Part D). -/
theorem leg_tube_smooth {S : ℕ} (hS : 0 < S) {f : CurveForm n} {b : CertifiedParameters n}
    {lt : LegTrack n} {y : (Fin n → ℝ) → ℝ → ℂ} (hl : TubeLeg S f b lt y)
    {U' : Set (Fin n → ℝ)} (hU' : IsOpen U') (hbU' : pbox b ⊆ U') {K1 K0 : (Fin n → ℝ) → ℂ}
    (hK1 : ContDiffOn ℝ 1 K1 U') (hK0 : ContDiffOn ℝ 1 K0 U') :
    ∃ (U : Set (Fin n → ℝ)) (Y : ℝ → (Fin n → ℝ) → ℂ), IsOpen U ∧ pbox b ⊆ U ∧ U ⊆ U' ∧
      (∀ x ∈ pbox b, ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ), Y t x = y x t) ∧
      (∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ),
        f.poly.eval x ((lt.spec.at x).point t) (Y t x) = 0 ∧
        (f.poly.pder .y).eval x ((lt.spec.at x).point t) (Y t x) ≠ 0 ∧
        f.secondDerivative.den.eval x ((lt.spec.at x).point t) (Y t x) ≠ 0) ∧
      XSmooth 0 (lt.endT : ℝ) U Y ∧
      XSmooth 0 (lt.endT : ℝ) U (fun t x => (legLift f lt.spec Y K1 K0 x).value t) ∧
      XSmooth 0 (lt.endT : ℝ) U (fun t x => (legLift f lt.spec Y K1 K0 x).phase t) := by
  obtain ⟨U, Y, hUo, hbU, hUU', hYe, hroot, hXY, hXFp, hXF⟩ :=
    lift_x_smooth hS hl.nn hl.krawczyk hl.den
      (fun x hx => CertifiedParameters.toBalls_contains hS hx) (pbox_isCompact b) hl.track hU' hbU' hK1 hK0
  simp only [Rat.cast_zero] at hYe hroot hXY hXFp hXF
  exact ⟨U, Y, hUo, hbU, hUU', hYe, hroot, hXY, hXFp, hXF⟩

/-- The lift built from `Y` agrees on the box with the production lift of the pointwise roots `y`
(`prim0` only reads `[0, t]`, where `Y = y`). -/
theorem legLift_eq_liftOf {f : CurveForm n} {b : CertifiedParameters n} {l : LegSpec n}
    {y : (Fin n → ℝ) → ℝ → ℂ} {Y : ℝ → (Fin n → ℝ) → ℂ} {K1 K0 : (Fin n → ℝ) → ℂ} {e : ℝ}
    (hY : ∀ x ∈ pbox b, ∀ t ∈ Set.Icc (0 : ℝ) e, Y t x = y x t) {x : Fin n → ℝ} (hx : x ∈ pbox b) :
    ∀ t ∈ Set.Icc (0 : ℝ) e, (legLift f l Y K1 K0 x).y t = y x t ∧
      (legLift f l Y K1 K0 x).value t = (liftOf f x (l.at x) (y x) (K1 x) (K0 x)).value t ∧
      (legLift f l Y K1 K0 x).phase t = (liftOf f x (l.at x) (y x) (K1 x) (K0 x)).phase t := by
  intro t ht
  have hint : ∀ u ∈ Set.uIcc (0 : ℝ) t, u ∈ Set.Icc (0 : ℝ) e := fun u hu => by
    rw [Set.uIcc_of_le ht.1] at hu
    exact ⟨hu.1, hu.2.trans ht.2⟩
  have hg : ∀ u ∈ Set.uIcc (0 : ℝ) t, legG f x (l.at x) (fun t => Y t x) u =
      legG f x (l.at x) (y x) u := fun u hu => by
    simp only [legG, hY x hx u (hint u hu)]
  have h1 : (legLift f l Y K1 K0 x).value t = (liftOf f x (l.at x) (y x) (K1 x) (K0 x)).value t := by
    simp only [legLift, liftOf, prim0]
    rw [intervalIntegral.integral_congr hg]
  refine ⟨hY x hx t ht, h1, ?_⟩
  simp only [legLift, liftOf, prim0]
  have hg2 : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      (K1 x + ∫ w in (0:ℝ)..u, legG f x (l.at x) (fun t => Y t x) w) * (l.at x).velocity =
      (K1 x + ∫ w in (0:ℝ)..u, legG f x (l.at x) (y x) w) * (l.at x).velocity := fun u hu => by
    have hu' : ∀ w ∈ Set.uIcc (0 : ℝ) u, legG f x (l.at x) (fun t => Y t x) w =
        legG f x (l.at x) (y x) w := fun w hw =>
      hg w (by
        rw [Set.uIcc_of_le (hint u hu).1] at hw
        rw [Set.uIcc_of_le ht.1]
        rw [Set.uIcc_of_le ht.1] at hu
        exact ⟨hw.1, hw.2.trans hu.2⟩)
    rw [intervalIntegral.integral_congr hu']
  rw [intervalIntegral.integral_congr hg2]

/-- The lift is affine in its start constants: `F' = K1 + F'₀`, `F = K0 + K1·t·v + F₀`, where `F'₀`, `F₀` are the lift
with zero constants (`v` the leg velocity). The `F` identity needs `F'₀ v` integrable on `[0, t]`. -/
theorem legLift_value_affine (f : CurveForm n) (l : LegSpec n) (Y : ℝ → (Fin n → ℝ) → ℂ)
    (K1 K0 : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (t : ℝ) :
    (legLift f l Y K1 K0 x).value t = K1 x + (legLift f l Y 0 0 x).value t := by
  simp only [legLift, liftOf, prim0, Pi.zero_apply, zero_add]

theorem legLift_phase_affine (f : CurveForm n) (l : LegSpec n) (Y : ℝ → (Fin n → ℝ) → ℂ)
    (K1 K0 : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (t : ℝ)
    (hi : IntervalIntegrable (fun u => (legLift f l Y 0 0 x).value u * (l.at x).velocity)
      MeasureTheory.volume 0 t) :
    (legLift f l Y K1 K0 x).phase t =
      K0 x + K1 x * (t * (l.at x).velocity) + (legLift f l Y 0 0 x).phase t := by
  have hv : ∀ u, (legLift f l Y K1 K0 x).value u * (l.at x).velocity =
      K1 x * (l.at x).velocity + (legLift f l Y 0 0 x).value u * (l.at x).velocity := fun u => by
    rw [legLift_value_affine]; ring
  have e1 : (legLift f l Y K1 K0 x).phase t =
      K0 x + ∫ u in (0 : ℝ)..t, (legLift f l Y K1 K0 x).value u * (l.at x).velocity := rfl
  have e0 : (legLift f l Y 0 0 x).phase t =
      0 + ∫ u in (0 : ℝ)..t, (legLift f l Y 0 0 x).value u * (l.at x).velocity := rfl
  rw [e1, e0, intervalIntegral.integral_congr (fun u _ => hv u),
    intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const]
  simp only [sub_zero, Complex.real_smul, zero_add]
  push_cast
  ring

theorem legLift_phase_eq (f : CurveForm n) (l : LegSpec n) (Y : ℝ → (Fin n → ℝ) → ℂ)
    (K1 K0 : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (t : ℝ) :
    (legLift f l Y K1 K0 x).phase t =
      K0 x + ∫ u in (0 : ℝ)..t, (legLift f l Y K1 K0 x).value u * (l.at x).velocity := rfl

set_option maxHeartbeats 3200000 in
/-- (b), the integrands the rows use: every differential's density along the lift is `XSmooth` on an open
neighbourhood of the box. `phase`, `phaseDerivative`, the moments `z^k dF` are products of the smooth
`value`, `phase`, `(point)^k` and the velocity; `dF / F` needs `F ≠ 0` on the box (`hF`), which persists on an
open neighbourhood (`XSmooth.nonvanishing_nhds`). -/
theorem leg_density_xsmooth (f : CurveForm n) (l : LegSpec n) (d : ClosedFormDifferential)
    {eT : ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) {Y : ℝ → (Fin n → ℝ) → ℂ} {K1 K0 : (Fin n → ℝ) → ℂ}
    (hv : XSmooth 0 eT U (fun t x => (legLift f l Y K1 K0 x).value t))
    (hp : XSmooth 0 eT U (fun t x => (legLift f l Y K1 K0 x).phase t))
    {K : Set (Fin n → ℝ)} (hKc : IsCompact K) (hKU : K ⊆ U)
    (hF : d = ClosedFormDifferential.logarithmicPhaseDerivative →
      ∀ x ∈ K, ∀ t ∈ Set.Icc (0 : ℝ) eT, (legLift f l Y K1 K0 x).phase t ≠ 0) :
    ∃ V : Set (Fin n → ℝ), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      XSmooth 0 eT V (fun t x => f.density x d (l.at x) (legLift f l Y K1 K0 x) t) := by
  have hvel : XSmooth 0 eT U (fun _ x => (l.at x).velocity) := XSmooth.of_x (contDiff_leg_velocity l)
  have hpt : XSmooth 0 eT U (fun t x => (l.at x).point t) := by
    have hsw : ContDiff ℝ 1 (fun q : ℝ × (Fin n → ℝ) => ((q.2, q.1) : (Fin n → ℝ) × ℝ)) :=
      ContDiff.prodMk contDiff_snd contDiff_fst
    have hp0 : ContDiff ℝ 1 (fun w : (Fin n → ℝ) × ℝ => (l.at w.1).point w.2) := contDiff_leg_point l
    have h1 : ContDiff ℝ 1 (fun q : ℝ × (Fin n → ℝ) => (l.at q.2).point q.1) := hp0.comp hsw
    exact XSmooth.of_contDiffOn isOpen_univ (Set.subset_univ _) h1.contDiffOn
  have hpow : ∀ k : ℕ, XSmooth 0 eT U (fun t x => ((l.at x).point t) ^ k) := by
    intro k
    induction k with
    | zero =>
      have e : (fun t x => ((l.at x).point t) ^ 0) = fun _ x => (fun _ : Fin n → ℝ => (1 : ℂ)) x := by
        funext t x; exact pow_zero _
      rw [e]
      exact XSmooth.of_x (a := 0) (b := eT) (U := U) contDiff_const
    | succ k ih =>
      have e : (fun t x => ((l.at x).point t) ^ (k + 1)) =
          fun t x => ((l.at x).point t) ^ k * (l.at x).point t := by
        funext t x; exact pow_succ _ _
      rw [e]
      exact ih.mul hpt
  have hdF : XSmooth 0 eT U (fun t x => (legLift f l Y K1 K0 x).value t * (l.at x).velocity) :=
    hv.mul hvel
  rcases d with _ | _ | k | _
  · exact ⟨U, hU, hKU, subset_rfl, hp.mul hvel⟩
  · exact ⟨U, hU, hKU, subset_rfl, hdF⟩
  · exact ⟨U, hU, hKU, subset_rfl, (hpow k).mul hdF⟩
  · obtain ⟨V, hVo, hKV, hVU, hVne⟩ := hp.nonvanishing_nhds hU hKc hKU (hF rfl)
    exact ⟨V, hVo, hKV, hVU, (hdF.mono hVU).div (hp.mono hVU) (fun s hs x hx => hVne x hx s hs)⟩

/-- A slice of an `XSmooth` family is continuous on `[a, b]`. -/
theorem _root_.CatalanCore.Uniform.Decay.Machine.XSmooth.continuousOn_t {a b : ℝ} {U : Set (Fin n → ℝ)}
    {g : ℝ → (Fin n → ℝ) → ℂ} (h : XSmooth a b U g) {x : Fin n → ℝ} (hx : x ∈ U) :
    ContinuousOn (fun t => g t x) (Set.Icc a b) :=
  h.cont.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, hx⟩)

/-- A slice of an `XSmooth` family is integrable on `[a, b]`. -/
theorem _root_.CatalanCore.Uniform.Decay.Machine.XSmooth.integrableOn_slice {a b : ℝ} {U : Set (Fin n → ℝ)} {g : ℝ → (Fin n → ℝ) → ℂ}
    (h : XSmooth a b U g) {x : Fin n → ℝ} (hx : x ∈ U) : MeasureTheory.IntegrableOn (fun t => g t x) (Set.Icc a b) :=
  (h.cont.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, hx⟩)).integrableOn_Icc

/-- THE TUBE INTEGRAL WITH START CONSTANTS DIFFERENTIABLE ONLY WITHIN A SET `B` (the box), for the rows linear in
the lift (`F dz`, `dF`, `z^k dF`), for ANY lift `s` anchored at `a` in affine form: `F' = K1 + v₀`,
`F = K0 + K1·(t − a)·v + p₀` on `[a, e]`, with `v₀`, `p₀` `XSmooth` on an open `U ⊇ B`. The integral is
`K1·∫A + K0·∫B' + ∫C` with `A`, `B'`, `C` `XSmooth`. (A leg anchored at `0`, `legLift_value_affine`,
`legLift_phase_affine`; a head anchored at `t₀`.) -/
theorem tube_integral_linear_differentiableWithinAt (f : CurveForm n) (l : LegSpec n) (d : ClosedFormDifferential)
    (hd : d ≠ ClosedFormDifferential.logarithmicPhaseDerivative) {a e : ℝ} (he : a ≤ e)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {v₀ p₀ : ℝ → (Fin n → ℝ) → ℂ}
    (hv0 : XSmooth a e U v₀) (hp0 : XSmooth a e U p₀)
    {B : Set (Fin n → ℝ)} (hBU : B ⊆ U) {K1 K0 : (Fin n → ℝ) → ℂ} {s : (Fin n → ℝ) → SheetLift}
    (hsv : ∀ x ∈ B, ∀ t ∈ Set.Icc a e, (s x).value t = K1 x + v₀ t x)
    (hsp : ∀ x ∈ B, ∀ t ∈ Set.Icc a e,
      (s x).phase t = K0 x + K1 x * (((t - a : ℝ) : ℂ) * (l.at x).velocity) + p₀ t x)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ B)
    (hK1 : DifferentiableWithinAt ℝ K1 B x₀) (hK0 : DifferentiableWithinAt ℝ K0 B x₀) :
    DifferentiableWithinAt ℝ (fun x => ∫ t in Set.Icc a e, f.density x d (l.at x) (s x) t) B x₀ := by
  have hvel : XSmooth a e U (fun _ x => (l.at x).velocity) := XSmooth.of_x (contDiff_leg_velocity l)
  have htc : XSmooth a e U (fun t (_ : Fin n → ℝ) => ((t - a : ℝ) : ℂ)) :=
    XSmooth.of_contDiffOn isOpen_univ (Set.subset_univ _)
      ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const)).contDiffOn)
  have hpt : XSmooth a e U (fun t x => (l.at x).point t) := by
    have hsw : ContDiff ℝ 1 (fun q : ℝ × (Fin n → ℝ) => ((q.2, q.1) : (Fin n → ℝ) × ℝ)) :=
      ContDiff.prodMk contDiff_snd contDiff_fst
    exact XSmooth.of_contDiffOn isOpen_univ (Set.subset_univ _) ((contDiff_leg_point l).comp hsw).contDiffOn
  have hpow : ∀ k : ℕ, XSmooth a e U (fun t x => ((l.at x).point t) ^ k) := by
    intro k
    induction k with
    | zero =>
      have e0 : (fun t x => ((l.at x).point t) ^ 0) = fun _ x => (fun _ : Fin n → ℝ => (1 : ℂ)) x := by
        funext t x; exact pow_zero _
      rw [e0]
      exact XSmooth.of_x (a := a) (b := e) (U := U) contDiff_const
    | succ k ih =>
      have e1 : (fun t x => ((l.at x).point t) ^ (k + 1)) =
          fun t x => ((l.at x).point t) ^ k * (l.at x).point t := by
        funext t x; exact pow_succ _ _
      rw [e1]
      exact ih.mul hpt
  have hzero : XSmooth a e U (fun _ _ => (0 : ℂ)) := XSmooth.of_x (a := a) (b := e) (U := U) contDiff_const
  obtain ⟨A, B', C, hA, hB', hC, hform⟩ : ∃ A B' C : ℝ → (Fin n → ℝ) → ℂ,
      XSmooth a e U A ∧ XSmooth a e U B' ∧ XSmooth a e U C ∧
      ∀ x ∈ B, ∀ t ∈ Set.Icc a e,
        f.density x d (l.at x) (s x) t = K1 x * A t x + K0 x * B' t x + C t x := by
    rcases d with _ | _ | k | _
    · refine ⟨fun t x => ((t - a : ℝ) : ℂ) * (l.at x).velocity * (l.at x).velocity, fun _ x => (l.at x).velocity,
        fun t x => p₀ t x * (l.at x).velocity, (htc.mul hvel).mul hvel, hvel, hp0.mul hvel, fun x hx t ht => ?_⟩
      show (s x).phase t * (l.at x).velocity = _
      rw [hsp x hx t ht]
      ring
    · refine ⟨fun _ x => (l.at x).velocity, fun _ _ => 0, fun t x => v₀ t x * (l.at x).velocity, hvel,
        hzero, hv0.mul hvel, fun x hx t ht => ?_⟩
      show (s x).value t * (l.at x).velocity = _
      rw [hsv x hx t ht]
      ring
    · refine ⟨fun t x => ((l.at x).point t) ^ k * (l.at x).velocity, fun _ _ => 0,
        fun t x => ((l.at x).point t) ^ k * (v₀ t x * (l.at x).velocity), (hpow k).mul hvel, hzero,
        (hpow k).mul (hv0.mul hvel), fun x hx t ht => ?_⟩
      show ((l.at x).point t) ^ k * ((s x).value t * (l.at x).velocity) = _
      rw [hsv x hx t ht]
      ring
    · exact absurd rfl hd
  have hsplit : ∀ x ∈ B, ∫ t in Set.Icc a e, f.density x d (l.at x) (s x) t =
      K1 x * (∫ t in Set.Icc a e, A t x) + K0 x * (∫ t in Set.Icc a e, B' t x) + ∫ t in Set.Icc a e, C t x := by
    intro x hx
    have h1 : MeasureTheory.IntegrableOn (fun t => K1 x * A t x) (Set.Icc a e) :=
      (hA.integrableOn_slice (hBU hx)).const_mul _
    have h2 : MeasureTheory.IntegrableOn (fun t => K0 x * B' t x) (Set.Icc a e) :=
      (hB'.integrableOn_slice (hBU hx)).const_mul _
    have h12 : MeasureTheory.IntegrableOn (fun t => K1 x * A t x + K0 x * B' t x) (Set.Icc a e) := h1.add h2
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun t ht => hform x hx t ht),
      MeasureTheory.integral_add h12 (hC.integrableOn_slice (hBU hx)), MeasureTheory.integral_add h1 h2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hIA := (hA.integral_differentiableAt he hU (hBU hx₀)).differentiableWithinAt (s := B)
  have hIB := (hB'.integral_differentiableAt he hU (hBU hx₀)).differentiableWithinAt (s := B)
  have hIC := (hC.integral_differentiableAt he hU (hBU hx₀)).differentiableWithinAt (s := B)
  exact (((hK1.mul hIA).add (hK0.mul hIB)).add hIC).congr (fun x hx => hsplit x hx) (hsplit x₀ hx₀)

/-- THE `dF / F` INTEGRAL IS DIFFERENTIABLE WITHIN A COMPACT SET (generic in the family): if `φ x` is jointly
continuous on `B × [a, e]`, has `t`-derivative `dd x t`, does not vanish, and its end values `φ · a`, `φ · e` are
differentiable within `B` at `x₀`, then `x ↦ ∫_a^e dd x / φ x` is. For `x` near `x₀` the ratio `φ x / φ x₀` stays
within `1/2` of `1` (uniform continuity), so `log_ratio_integral` gives
`I x = I x₀ + Log(φ x e / φ x₀ e) − Log(φ x a / φ x₀ a)`. -/
theorem log_integral_differentiableWithinAt {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : Set X} (hB : IsCompact B) {a e : ℝ} (he : a ≤ e) {φ dd : X → ℝ → ℂ}
    (hφc : ContinuousOn (fun q : X × ℝ => φ q.1 q.2) (B ×ˢ Set.Icc a e))
    (hddc : ∀ x ∈ B, ContinuousOn (dd x) (Set.Icc a e))
    (hφd : ∀ x ∈ B, ∀ t ∈ Set.Ioo a e, HasDerivAt (φ x) (dd x t) t)
    (hne : ∀ x ∈ B, ∀ t ∈ Set.Icc a e, φ x t ≠ 0) {x₀ : X} (hx₀ : x₀ ∈ B)
    (hend : ∀ s ∈ ({a, e} : Set ℝ), DifferentiableWithinAt ℝ (fun x => φ x s) B x₀) :
    DifferentiableWithinAt ℝ (fun x => ∫ t in a..e, dd x t / φ x t) B x₀ := by
  have hφx : ∀ x ∈ B, ContinuousOn (φ x) (Set.Icc a e) := fun x hx =>
    hφc.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hx, ht⟩)
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Set.Icc a e, m ≤ ‖φ x₀ t‖ := by
    obtain ⟨t₁, ht₁, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 he) (hφx x₀ hx₀).norm
    exact ⟨‖φ x₀ t₁‖, norm_pos_iff.2 (hne x₀ hx₀ t₁ ht₁), fun t ht => hmin ht⟩
  have hclose : ∀ᶠ x in 𝓝[B] x₀, x ∈ B ∧ ∀ t ∈ Set.Icc a e, ‖φ x t - φ x₀ t‖ ≤ m / 2 := by
    have hu := (hB.prod isCompact_Icc).uniformContinuousOn_of_continuous hφc
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hu (m / 2) (by positivity)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x₀ hδ)]
      with x hxB hxd
    refine ⟨hxB, fun t ht => ?_⟩
    have hd : dist ((x, t) : X × ℝ) (x₀, t) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hxd
    rw [← dist_eq_norm]
    exact (hδ' (x, t) ⟨hxB, ht⟩ (x₀, t) ⟨hx₀, ht⟩ hd).le
  have hint : ∀ x ∈ B, IntervalIntegrable (fun t => dd x t / φ x t) MeasureTheory.volume a e := fun x hx =>
    ((hddc x hx).div (hφx x hx) (hne x hx)).intervalIntegrable_of_Icc he
  have hev : ∀ᶠ x in 𝓝[B] x₀, ∫ t in a..e, dd x t / φ x t =
      (∫ t in a..e, dd x₀ t / φ x₀ t) +
        (Complex.log (φ x e / φ x₀ e) - Complex.log (φ x a / φ x₀ a)) := by
    filter_upwards [hclose] with x ⟨hxB, hcl⟩
    have hslit : ∀ t ∈ Set.Icc a e, φ x t / φ x₀ t ∈ Complex.slitPlane := fun t ht =>
      slit_of_close (ratio_close hm0 (hm t ht) (hcl t ht))
    have hlr := log_ratio_integral he (hφx x hxB) (hφx x₀ hx₀) (hφd x hxB) (hφd x₀ hx₀) (hne x hxB)
      (hne x₀ hx₀) hslit ((hint x hxB).sub (hint x₀ hx₀))
    rw [intervalIntegral.integral_sub (hint x hxB) (hint x₀ hx₀)] at hlr
    linear_combination hlr
  have hlog1 : ∀ s ∈ ({a, e} : Set ℝ), s ∈ Set.Icc a e →
      DifferentiableWithinAt ℝ (fun x => Complex.log (φ x s / φ x₀ s)) B x₀ := by
    intro s hs hs'
    have hz : φ x₀ s / φ x₀ s ∈ Complex.slitPlane := by
      rw [div_self (hne x₀ hx₀ s hs')]; exact Complex.one_mem_slitPlane
    have hq : DifferentiableWithinAt ℝ (fun x => φ x s / φ x₀ s) B x₀ := dwa_div_const (hend s hs) _
    exact ((Complex.differentiableAt_log hz).restrictScalars ℝ).comp_differentiableWithinAt x₀ hq
  have hLd := (hlog1 e (by simp) ⟨he, le_rfl⟩).sub (hlog1 a (by simp) ⟨le_rfl, he⟩)
  exact ((differentiableWithinAt_const _).add hLd).congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hx₀)


/-- THE TUBE INTEGRAL OF `dF / F` WITH START CONSTANTS DIFFERENTIABLE ONLY WITHIN A COMPACT SET `B`, in the affine
form of the lift: `F' = K1 + v₀`, `F = K0 + K1·t·v + p₀`, with `v₀`, `p₀` `XSmooth` and `∂ₜp₀ = v₀ v`. An instance of
`log_integral_differentiableWithinAt`. -/
theorem tube_integral_log_differentiableWithinAt {a e : ℝ} (he : a ≤ e) {U : Set (Fin n → ℝ)}
    {v₀ p₀ : ℝ → (Fin n → ℝ) → ℂ} (hv0 : XSmooth a e U v₀) (hp0 : XSmooth a e U p₀)
    {vel : (Fin n → ℝ) → ℂ} (hvel : ContDiff ℝ 1 vel)
    {B : Set (Fin n → ℝ)} (hB : IsCompact B) (hBU : B ⊆ U) {K1 K0 : (Fin n → ℝ) → ℂ}
    (hK1c : ContinuousOn K1 B) (hK0c : ContinuousOn K0 B) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ B)
    (hK1 : DifferentiableWithinAt ℝ K1 B x₀) (hK0 : DifferentiableWithinAt ℝ K0 B x₀)
    (hpd : ∀ x ∈ B, ∀ t ∈ Set.Ioo a e, HasDerivAt (fun t => p₀ t x) (v₀ t x * vel x) t)
    (hne : ∀ x ∈ B, ∀ t ∈ Set.Icc a e, K0 x + K1 x * (((t - a : ℝ) : ℂ) * vel x) + p₀ t x ≠ 0) :
    DifferentiableWithinAt ℝ (fun x => ∫ t in a..e,
      (K1 x + v₀ t x) * vel x / (K0 x + K1 x * (((t - a : ℝ) : ℂ) * vel x) + p₀ t x)) B x₀ := by
  have hp0c : ContinuousOn (fun q : (Fin n → ℝ) × ℝ => p₀ q.2 q.1) (B ×ˢ Set.Icc a e) :=
    hp0.cont.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun q hq => ⟨hq.2, hBU hq.1⟩)
  have hφc : ContinuousOn (fun q : (Fin n → ℝ) × ℝ => K0 q.1 + K1 q.1 * (((q.2 - a : ℝ) : ℂ) * vel q.1) + p₀ q.2 q.1)
      (B ×ˢ Set.Icc a e) :=
    ((hK0c.comp continuousOn_fst (fun q (hq : q ∈ B ×ˢ Set.Icc a e) => hq.1)).add
      ((hK1c.comp continuousOn_fst (fun q (hq : q ∈ B ×ˢ Set.Icc a e) => hq.1)).mul
        ((Complex.continuous_ofReal.comp (continuous_snd.sub continuous_const)).continuousOn.mul
          (hvel.continuous.comp continuous_fst).continuousOn))).add hp0c
  have hddc : ∀ x ∈ B, ContinuousOn (fun t => (K1 x + v₀ t x) * vel x) (Set.Icc a e) := fun x hx =>
    (continuousOn_const.add (hv0.cont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun t ht => ⟨ht, hBU hx⟩))).mul continuousOn_const
  have hφd : ∀ x ∈ B, ∀ t ∈ Set.Ioo a e,
      HasDerivAt (fun t : ℝ => K0 x + K1 x * (((t - a : ℝ) : ℂ) * vel x) + p₀ t x) ((K1 x + v₀ t x) * vel x) t := by
    intro x hx t ht
    have h1 := ((((hasDerivAt_id t).sub_const a).ofReal_comp).mul_const (vel x)).const_mul (K1 x)
    refine (((hasDerivAt_const t (K0 x)).add h1).add (hpd x hx t ht)).congr_deriv ?_
    push_cast
    ring
  have hend : ∀ s ∈ ({a, e} : Set ℝ), DifferentiableWithinAt ℝ
      (fun x => K0 x + K1 x * (((s - a : ℝ) : ℂ) * vel x) + p₀ s x) B x₀ := by
    intro s hs
    have hs' : s ∈ Set.Icc a e := by
      rcases hs with rfl | hs
      · exact ⟨le_rfl, he⟩
      · rw [Set.mem_singleton_iff.1 hs]; exact ⟨he, le_rfl⟩
    exact (hK0.add (hK1.mul ((differentiableWithinAt_const ((s - a : ℝ) : ℂ)).mul
      ((hvel.differentiable one_ne_zero x₀).differentiableWithinAt)))).add
      (hp0.diff s hs' x₀ (hBU hx₀)).differentiableWithinAt
  exact log_integral_differentiableWithinAt
    (φ := fun x (t : ℝ) => K0 x + K1 x * (((t - a : ℝ) : ℂ) * vel x) + p₀ t x) (dd := fun x t => (K1 x + v₀ t x) * vel x)
    hB he hφc hddc hφd hne hx₀ hend


/-- (b), the leg integral: differentiable at every point of the open set. The Lebesgue integral over the
leg domain `[0, 1]` is the interval integral of an `XSmooth` family (`leg_domain_of_ne_ray`). -/
theorem leg_integral_differentiableAt (f : CurveForm n) (l : LegSpec n) (d : ClosedFormDifferential)
    (hsh : l.shape ≠ LegShape.ray) {V : Set (Fin n → ℝ)} (hV : IsOpen V) {Y : ℝ → (Fin n → ℝ) → ℂ}
    {K1 K0 : (Fin n → ℝ) → ℂ}
    (hd : XSmooth 0 1 V (fun t x => f.density x d (l.at x) (legLift f l Y K1 K0 x) t))
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ V) :
    DifferentiableAt ℝ (fun x => ∫ t in (l.at x).domain,
      f.density x d (l.at x) (legLift f l Y K1 K0 x) t) x₀ := by
  have e : ∀ x, (l.at x).domain = Set.Icc 0 1 := fun x => leg_domain_of_ne_ray _ hsh
  simp_rw [e]
  exact hd.integral_differentiableAt zero_le_one hV hx₀

end Leg

/-! ## §C The end part: a chart at a singular last end (finite part analytic in `x`) -/

section End

variable {n : ℕ}

/-- The finite part absorbs an additive constant when it exists. -/
theorem finitePart_const_add {I : ℝ → ℂ} (h : ∃ (e : ℕ) (P : Polynomial ℂ) (r L : ℂ), 0 < e ∧
    HasFinitePartE e I P r L) (c : ℂ) : finitePart (fun ε => c + I ε) = c + finitePart I := by
  obtain ⟨e, P, r, L, he, h1⟩ := h
  have h2 : HasFinitePartE e (fun ε => c + I ε) P r (c + L) := by
    refine ⟨h1.1, ?_⟩
    have := h1.2.const_add c
    refine this.congr (fun ε => ?_)
    ring
  rw [finitePart_eqE he h2, finitePart_eqE he h1]

/-- The existence of the finite part of the tail integral of every differential at a chord end, from the
computed check `tailBall? ... = some _` (`tailBall?_sound`). -/
theorem chart_end_hfin_win {S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
    (b : CertifiedParameters n) {l : LegSpec n} {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (d : ClosedFormDifferential) (s : (Fin n → ℝ) → SheetLift) {f1 f0 B0 : FBall}
    (hB : tailBall? S st f (b.toBalls S) l ch tail zr tauS cert d f1 f0 = some B0)
    (hwin : ∀ x, b.Mem x → TailWin S f x l tail (s x) ∧ f1.Contains S ((s x).value tail.t₁) ∧
      f0.Contains S ((s x).phase tail.t₁)) :
    ∀ x, b.Mem x → ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
      (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε), f.density x d (l.at x) (s x) t) P r L := by
  intro x hx
  obtain ⟨hw, hf1, hf0⟩ := hwin x hx
  obtain ⟨⟨P, r, L, h, -⟩, -⟩ :=
    tailBall?_sound_win hS f st b cert hx l tail zr tauS ch htd htube hw d hB hf1 hf0
  exact ⟨P, r, L, h⟩

/-- (c) The end part of the last leg, `FP ∫_{t₁}^{1-ε} density`, is differentiable within the box, for a
chart-ended last leg whose chart passes the computed check `ch.valid`, and whose tail passes the computed check
`tailBall? ... d = some _` (for `d = dF / F` this is `tailLogBall?`, which also certifies that `F` has the
leading behaviour `ρ^{-p} (a + O(ρ))` with `a ≠ 0` along the tail). `s x` is the lift on the leg, the one
`liftOf` of the tube data (`TailCtx`) with junction values in the balls `f1, f0` of the check. The junction data
`(y, F', F)(t₁; x)` are differentiable within the box (`hyt`, `hut`, `hvt`, by `leg_tube_smooth`).
The four cases are `chord_end_phaseDerivative`, `chord_end_moment`, `chord_end_phase`, `chord_end_log`. -/
theorem chart_end_differentiableWithinAt_win {S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
    (b : CertifiedParameters n) {l : LegSpec n} {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (hvalid : ch.valid S st f (b.toBalls S) cert tail zr tauS = true)
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (d : ClosedFormDifferential) (s : (Fin n → ℝ) → SheetLift)
    (hadm : ∀ x, b.Mem x → f.LiftAdmissible x (l.at x) (s x))
    (hdisc : ∀ x, b.Mem x → ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S ((s x).y t))
    (hyt : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').y tail.t₁) (pbox b) x)
    (hut : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').value tail.t₁) (pbox b) x)
    (hvt : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').phase tail.t₁) (pbox b) x)
    {f1 f0 B0 : FBall}
    (hB : tailBall? S st f (b.toBalls S) l ch tail zr tauS cert d f1 f0 = some B0)
    (hwin : ∀ x, b.Mem x → TailWin S f x l tail (s x) ∧ f1.Contains S ((s x).value tail.t₁) ∧
      f0.Contains S ((s x).phase tail.t₁)) :
    ∀ x, b.Mem x → DifferentiableWithinAt ℝ
      (fun x' => finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
        f.density x' d (l.at x') (s x') t) (pbox b) x := by
  intro x₀ hx₀
  have h00 : (0 : ℝ) ≤ tail.t₀ := (hwin x₀ hx₀).1.h00
  have hyt' : ∀ x, b.Mem x → ContinuousWithinAt (fun x' => (s x').y tail.t₁) (pbox b) x :=
    fun x hx => (hyt x hx).continuousWithinAt
  have hfin := chart_end_hfin_win hS f st b htd htube d s hB hwin
  cases d with
  | logarithmicPhaseDerivative =>
    exact chord_end_log_win hS f st b htd hvalid h00 ht01 ht1 htube s hadm hdisc hyt' hut hvt
      (by simpa [tailBall?] using hB) hwin hx₀
  | phase =>
    exact chord_end_phase hS f st b htd hvalid h00 ht01 ht1 htube s hadm hdisc hyt' hut hvt hfin hx₀
  | phaseDerivative =>
    exact chord_end_phaseDerivative hS f st b htd hvalid h00 ht01 ht1 htube s hadm hdisc hyt' hut hfin hx₀
  | phaseDerivativeMoment k =>
    exact chord_end_moment hS f st k b htd hvalid h00 ht01 ht1 htube s hadm hdisc hyt' hut hfin hx₀

/-- The existence of the finite part of the tail integral of every differential at an end at infinity, from the
computed check. -/
theorem ray_end_hfin_win {S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {l : LegSpec n} {ch : EndChart n}
    {tail tailI : TubePiece} {zr tauS : FBall}
    (hh : rayHand S (b.toBalls S) ch.κ tail = some tailI)
    (htd : TailData S ch (LegSpec.rayChord (1 / tail.t₀)) (b.toBalls S) tailI zr tauS)
    (htube : krawczykDisc S (f.rayInverted l.start l.finish ch.κ).poly (b.toBalls S)
      ((LegSpec.rayChord (n := n) (1 / tail.t₀)).pieceBall S (b.toBalls S) tailI.t₀ tailI.t₁) tailI.disc = true)
    (d : ClosedFormDifferential) (s : (Fin n → ℝ) → SheetLift) {f1 f0 B0 : FBall} {J : TailJet}
    (hJ : tailJetRay? S st f (b.toBalls S) l ch tail tailI zr tauS cert f1 = some J)
    (hBJ : tailBallOfJetAll? S ch.e J d f0 = some B0)
    (hwin : ∀ x, b.Mem x → RayWin S f x l tail (s x) ∧ f1.Contains S ((s x).value tail.t₁) ∧
      f0.Contains S ((s x).phase tail.t₁)) :
    ∀ x, b.Mem x → ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
      (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 / ε), f.density x d (l.at x) (s x) t) P r L := by
  intro x hx
  obtain ⟨hw, hf1, hf0⟩ := hwin x hx
  obtain ⟨⟨P, r, L, h, -⟩, -⟩ :=
    tailBallRay?_sound_win hS f st b cert hx l tail tailI zr tauS ch hh htd htube hw d hJ hBJ hf1 hf0
  exact ⟨P, r, L, h⟩

/-- (c') The end part of the last leg at INFINITY (a ray), `FP ∫_{T₁}^{1/ε} density`, is differentiable within
the box. `tail` is the original last piece `[Ta, T₁]` and `tailI` its hand-off to the inverted curve; the end chart
is a chord chart of `f.rayInverted`. The four cases are `ray_end_phaseDerivative`, `ray_end_moment`,
`ray_end_phase`, `ray_end_log`; the hypothesis is the computed check `tailBallRay? ... = some _`. -/
theorem ray_end_differentiableWithinAt_win {S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
    (b : CertifiedParameters n) {l : LegSpec n} (hl : l.shape = LegShape.ray) {ch : EndChart n}
    {tail tailI : TubePiece} {zr tauS : FBall} {cert : PrincipalCert n}
    (hh : rayHand S (b.toBalls S) ch.κ tail = some tailI)
    (htd : TailData S ch (LegSpec.rayChord (1 / tail.t₀)) (b.toBalls S) tailI zr tauS)
    (hvalid : ch.valid S st (f.rayInverted l.start l.finish ch.κ) (b.toBalls S) cert tailI zr tauS = true)
    (htube : krawczykDisc S (f.rayInverted l.start l.finish ch.κ).poly (b.toBalls S)
      ((LegSpec.rayChord (n := n) (1 / tail.t₀)).pieceBall S (b.toBalls S) tailI.t₀ tailI.t₁) tailI.disc = true)
    (d : ClosedFormDifferential) (s : (Fin n → ℝ) → SheetLift)
    (hadm : ∀ x, b.Mem x → f.LiftAdmissible x (l.at x) (s x))
    (hyt : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').y tail.t₁) (pbox b) x)
    (hut : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').value tail.t₁) (pbox b) x)
    (hvt : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').phase tail.t₁) (pbox b) x)
    {f1 f0 B0 : FBall}
    (hB : tailBallRay? S st f (b.toBalls S) l ch tail zr tauS cert d f1 f0 = some B0)
    (hwin : ∀ x, b.Mem x → RayWin S f x l tail (s x) ∧ f1.Contains S ((s x).value tail.t₁) ∧
      f0.Contains S ((s x).phase tail.t₁)) :
    ∀ x, b.Mem x → DifferentiableWithinAt ℝ
      (fun x' => finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 / ε),
        f.density x' d (l.at x') (s x') t) (pbox b) x := by
  intro x₀ hx₀
  obtain ⟨tailI', J, hh', hJ, hBJ⟩ := tailBallRay?_eq hB
  have e0 := Option.some.inj (hh.symm.trans hh')
  subst e0
  obtain ⟨hw₀, ht01I, ht1I, hinvT, hI0⟩ := rayHand_facts hh
  have hI0q : tailI.t₀ = 0 := (rayHand_spec hh).2.2.1
  have hyt' : ∀ x, b.Mem x → ContinuousWithinAt (fun x' => (s x').y tail.t₁) (pbox b) x :=
    fun x hx => (hyt x hx).continuousWithinAt
  have hfin := ray_end_hfin_win hS f st b cert hh htd htube d s hJ hBJ hwin
  have hdisc : ∀ x, b.Mem x → ∀ u ∈ Set.Ioo (tailI.t₀ : ℝ) tailI.t₁,
      tailI.disc.Contains S ((s x).y (invT (1 / tail.t₀) u) * ((invW (1 / tail.t₀) u : ℝ) : ℂ) ^ ch.κ) := by
    intro x hx u hu
    obtain ⟨hw, -, -⟩ := hwin x hx
    rw [hI0q, Rat.cast_zero] at hu
    exact rayHand_sound hS (CertifiedParameters.toBalls_contains hS hx) hh hw.hdisc u hu
  rw [← hinvT]
  have hfin' : ∀ x, b.Mem x → ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
      (fun ε : ℝ => ∫ t in invT (1 / tail.t₀) (tailI.t₁ : ℝ)..(1 / ε), f.density x d (l.at x) (s x) t) P r L := by
    intro x hx
    rw [hinvT]; exact hfin x hx
  have hyt'' : ∀ x, b.Mem x → ContinuousWithinAt (fun x' => (s x').y (invT (1 / tail.t₀) tailI.t₁))
      (pbox b) x := fun x hx => by rw [hinvT]; exact hyt' x hx
  have hut'' : ∀ x, b.Mem x → DifferentiableWithinAt ℝ
      (fun x' => (s x').value (invT (1 / tail.t₀) tailI.t₁)) (pbox b) x := fun x hx => by
    rw [hinvT]; exact hut x hx
  have hvt'' : ∀ x, b.Mem x → DifferentiableWithinAt ℝ
      (fun x' => (s x').phase (invT (1 / tail.t₀) tailI.t₁)) (pbox b) x := fun x hx => by
    rw [hinvT]; exact hvt x hx
  cases d with
  | logarithmicPhaseDerivative =>
    rw [hinvT]
    exact ray_end_log_win hS f st b cert hl hh htd hvalid htube s hadm hyt' hut hvt hJ
      (by simpa [tailBallOfJetAll?] using hBJ) hwin hx₀
  | phase =>
    exact ray_end_phase hS f st b l.start l.finish ch.κ hw₀ hl rfl rfl htd hvalid ht01I ht1I htube s hadm
      hdisc hyt'' hut'' hvt'' hfin' hx₀
  | phaseDerivative =>
    exact ray_end_phaseDerivative hS f st b l.start l.finish ch.κ hw₀ hl rfl rfl htd hvalid ht01I ht1I htube s
      hadm hdisc hyt'' hut'' hfin' hx₀
  | phaseDerivativeMoment k =>
    exact ray_end_moment hS f st k b l.start l.finish ch.κ hw₀ hl rfl rfl htd hvalid ht01I ht1I htube s
      hadm hdisc hyt'' hut'' hfin' hx₀



/-! ### The anchored forms (the lifts are `liftOf` of the tube data, anchored at `0`)

Each of the following is the corresponding `_win` theorem for the family `s x = liftOf f x (l.at x) yg c1 c0`
(`TailCtx` / `RayCtx` on all of `[0,1)` / `[0,∞)`), through `TailCtx.win_family` / `RayCtx.win_family`. -/

theorem chart_end_hfin {S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
    (b : CertifiedParameters n) {l : LegSpec n} {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (d : ClosedFormDifferential) (s : (Fin n → ℝ) → SheetLift) {f1 f0 B0 : FBall}
    (hB : tailBall? S st f (b.toBalls S) l ch tail zr tauS cert d f1 f0 = some B0)
    (hlift : ∀ x, b.Mem x → ∃ (yg : ℝ → ℂ) (c1 c0 : ℂ), TailCtx S f x l tail yg ∧
      s x = liftOf f x (l.at x) yg c1 c0 ∧ f1.Contains S ((s x).value tail.t₁) ∧
      f0.Contains S ((s x).phase tail.t₁)) :
    ∀ x, b.Mem x → ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
      (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε), f.density x d (l.at x) (s x) t) P r L :=
  chart_end_hfin_win hS f st b htd htube d s hB (TailCtx.win_family b s hlift)

theorem chart_end_differentiableWithinAt {S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
    (b : CertifiedParameters n) {l : LegSpec n} {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (hvalid : ch.valid S st f (b.toBalls S) cert tail zr tauS = true)
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (d : ClosedFormDifferential) (s : (Fin n → ℝ) → SheetLift)
    (hadm : ∀ x, b.Mem x → f.LiftAdmissible x (l.at x) (s x))
    (hdisc : ∀ x, b.Mem x → ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S ((s x).y t))
    (hyt : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').y tail.t₁) (pbox b) x)
    (hut : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').value tail.t₁) (pbox b) x)
    (hvt : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').phase tail.t₁) (pbox b) x)
    {f1 f0 B0 : FBall}
    (hB : tailBall? S st f (b.toBalls S) l ch tail zr tauS cert d f1 f0 = some B0)
    (hlift : ∀ x, b.Mem x → ∃ (yg : ℝ → ℂ) (c1 c0 : ℂ), TailCtx S f x l tail yg ∧
      s x = liftOf f x (l.at x) yg c1 c0 ∧ f1.Contains S ((s x).value tail.t₁) ∧
      f0.Contains S ((s x).phase tail.t₁)) :
    ∀ x, b.Mem x → DifferentiableWithinAt ℝ
      (fun x' => finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
        f.density x' d (l.at x') (s x') t) (pbox b) x :=
  chart_end_differentiableWithinAt_win hS f st b htd hvalid ht01 ht1 htube d s hadm hdisc hyt hut hvt hB
    (TailCtx.win_family b s hlift)

theorem ray_end_hfin {S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {l : LegSpec n} {ch : EndChart n}
    {tail tailI : TubePiece} {zr tauS : FBall}
    (hh : rayHand S (b.toBalls S) ch.κ tail = some tailI)
    (htd : TailData S ch (LegSpec.rayChord (1 / tail.t₀)) (b.toBalls S) tailI zr tauS)
    (htube : krawczykDisc S (f.rayInverted l.start l.finish ch.κ).poly (b.toBalls S)
      ((LegSpec.rayChord (n := n) (1 / tail.t₀)).pieceBall S (b.toBalls S) tailI.t₀ tailI.t₁) tailI.disc = true)
    (d : ClosedFormDifferential) (s : (Fin n → ℝ) → SheetLift) {f1 f0 B0 : FBall} {J : TailJet}
    (hJ : tailJetRay? S st f (b.toBalls S) l ch tail tailI zr tauS cert f1 = some J)
    (hBJ : tailBallOfJetAll? S ch.e J d f0 = some B0)
    (hlift : ∀ x, b.Mem x → ∃ (yg : ℝ → ℂ) (c1 c0 : ℂ), RayCtx S f x l tail yg ∧
      s x = liftOf f x (l.at x) yg c1 c0 ∧ f1.Contains S ((s x).value tail.t₁) ∧
      f0.Contains S ((s x).phase tail.t₁)) :
    ∀ x, b.Mem x → ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
      (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 / ε), f.density x d (l.at x) (s x) t) P r L :=
  ray_end_hfin_win hS f st b cert hh htd htube d s hJ hBJ (RayCtx.win_family b s hlift)

theorem ray_end_differentiableWithinAt {S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
    (b : CertifiedParameters n) {l : LegSpec n} (hl : l.shape = LegShape.ray) {ch : EndChart n}
    {tail tailI : TubePiece} {zr tauS : FBall} {cert : PrincipalCert n}
    (hh : rayHand S (b.toBalls S) ch.κ tail = some tailI)
    (htd : TailData S ch (LegSpec.rayChord (1 / tail.t₀)) (b.toBalls S) tailI zr tauS)
    (hvalid : ch.valid S st (f.rayInverted l.start l.finish ch.κ) (b.toBalls S) cert tailI zr tauS = true)
    (htube : krawczykDisc S (f.rayInverted l.start l.finish ch.κ).poly (b.toBalls S)
      ((LegSpec.rayChord (n := n) (1 / tail.t₀)).pieceBall S (b.toBalls S) tailI.t₀ tailI.t₁) tailI.disc = true)
    (d : ClosedFormDifferential) (s : (Fin n → ℝ) → SheetLift)
    (hadm : ∀ x, b.Mem x → f.LiftAdmissible x (l.at x) (s x))
    (hyt : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').y tail.t₁) (pbox b) x)
    (hut : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').value tail.t₁) (pbox b) x)
    (hvt : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').phase tail.t₁) (pbox b) x)
    {f1 f0 B0 : FBall}
    (hB : tailBallRay? S st f (b.toBalls S) l ch tail zr tauS cert d f1 f0 = some B0)
    (hlift : ∀ x, b.Mem x → ∃ (yg : ℝ → ℂ) (c1 c0 : ℂ), RayCtx S f x l tail yg ∧
      s x = liftOf f x (l.at x) yg c1 c0 ∧ f1.Contains S ((s x).value tail.t₁) ∧
      f0.Contains S ((s x).phase tail.t₁)) :
    ∀ x, b.Mem x → DifferentiableWithinAt ℝ
      (fun x' => finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 / ε),
        f.density x' d (l.at x') (s x') t) (pbox b) x :=
  ray_end_differentiableWithinAt_win hS f st b hl hh htd hvalid htube d s hadm hyt hut hvt hB
    (RayCtx.win_family b s hlift)

/-! ### The start of a leg at an integrable branch end (moved from `Period/StartDeriv`, 6 Dec night) -/


/-- The start finite part is the negative of the end finite part of the reversed leg along the reflected lift
(given that the latter exists, with ramification `e > 0`). -/
theorem start_finitePart_eq_neg {f : CurveForm n} {x : Fin n → ℝ} {l : LegSpec n} {head : TubePiece}
    {s : SheetLift} {d : ClosedFormDifferential} {e : ℕ} (he : 0 < e) (hsh : l.shape ≠ LegShape.ray)
    {P : Polynomial ℂ} {r L : ℂ}
    (h : HasFinitePartE e (fun ε : ℝ => ∫ t in (head.rev.t₁ : ℝ)..(1 - ε),
      f.density x d (l.rev.at x) s.refl t) P r L) :
    (finitePart fun ε : ℝ => ∫ t in ε..(head.t₀ : ℝ), f.density x d (l.at x) s t) =
      -finitePart (fun ε : ℝ => ∫ t in (head.rev.t₁ : ℝ)..(1 - ε), f.density x d (l.rev.at x) s.refl t) := by
  have hr1 : (((head.rev.t₁ : ℚ) : ℝ)) = 1 - (head.t₀ : ℝ) := head.rev_t1
  rw [finitePart_eqE he h]
  have h' : HasFinitePartE e (fun ε : ℝ => ∫ t in (1 - (head.t₀ : ℝ))..(1 - ε),
      f.density x d (l.rev.at x) s.refl t) P r L := by rw [← hr1]; exact h
  exact finitePart_eqE he (CurveForm.hasFinitePartE_start_of_rev f x d l hsh s (head.t₀ : ℝ) h')

/-- The window of the reflected lift at the head, with the anchors transported to `t₀`. -/
theorem start_refl_win {S : ℕ} {f : CurveForm n} {x : Fin n → ℝ} {l : LegSpec n} {head : TubePiece}
    (hsh : l.shape ≠ LegShape.ray) (hh01 : (head.t₀ : ℝ) < head.t₁) (hh0 : 0 < (head.t₀ : ℝ))
    (hh1 : (head.t₁ : ℝ) ≤ 1) {s : SheetLift} (hadm : f.LiftAdmissible x (l.at x) s)
    (hdisc : ∀ t ∈ Set.Ioo (head.t₀ : ℝ) head.t₁, head.disc.Contains S (s.y t))
    (hvc : ContinuousOn s.value (Set.Ioc 0 (head.t₀ : ℝ)))
    (hphc : ContinuousOn s.phase (Set.Ioc 0 (head.t₀ : ℝ))) {f1 f0 : FBall}
    (hf1 : f1.Contains S (s.value head.t₀)) (hf0 : f0.Contains S (s.phase head.t₀)) :
    TailWin S f x l.rev head.rev s.refl ∧ f1.Contains S (s.refl.value head.rev.t₁) ∧
      f0.Contains S (s.refl.phase head.rev.t₁) := by
  have hr1 : (((head.rev.t₁ : ℚ) : ℝ)) = 1 - (head.t₀ : ℝ) := head.rev_t1
  refine ⟨headWin hsh hh01 hh0 hh1 hadm hdisc hvc hphc, ?_, ?_⟩
  · rw [SheetLift.refl_value, hr1, sub_sub_cancel]; exact hf1
  · rw [SheetLift.refl_phase, hr1, sub_sub_cancel]; exact hf0

/-- The start finite part of a leg that starts at an integrable branch end is differentiable within the box,
for every differential. The hypotheses are the computed checks of the head (`TailData` and `ch.valid` of the
reversed chart data, `krawczykDisc` of the head piece, `headBall? = some _`) and the window facts of the lift
`s x` on the head `(0, t₀]` with the anchors `f1 ∋ F'(t₀)`, `f0 ∋ F(t₀)`. -/
theorem start_finitePart_differentiableWithinAt {S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
    (b : CertifiedParameters n) {l : LegSpec n} {ch : EndChart n} {head : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (htd : TailData S ch l.rev (b.toBalls S) head.rev zr tauS)
    (hvalid : ch.valid S st f (b.toBalls S) cert head.rev zr tauS = true)
    (hh01 : (head.t₀ : ℝ) < head.t₁) (hh0 : 0 < (head.t₀ : ℝ)) (hh1 : (head.t₁ : ℝ) ≤ 1)
    (htube : krawczykDisc S f.poly (b.toBalls S)
      (l.rev.pieceBall S (b.toBalls S) head.rev.t₀ head.rev.t₁) head.rev.disc = true)
    (d : ClosedFormDifferential) (s : (Fin n → ℝ) → SheetLift)
    (hadm : ∀ x, b.Mem x → f.LiftAdmissible x (l.at x) (s x))
    (hdisc : ∀ x, b.Mem x → ∀ t ∈ Set.Ioo (head.t₀ : ℝ) head.t₁, head.disc.Contains S ((s x).y t))
    (hvc : ∀ x, b.Mem x → ContinuousOn (s x).value (Set.Ioc 0 (head.t₀ : ℝ)))
    (hphc : ∀ x, b.Mem x → ContinuousOn (s x).phase (Set.Ioc 0 (head.t₀ : ℝ)))
    (hyt : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').y head.t₀) (pbox b) x)
    (hut : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').value head.t₀) (pbox b) x)
    (hvt : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').phase head.t₀) (pbox b) x)
    {f1 f0 B : FBall}
    (hB : headBall? S st f (b.toBalls S) l ch head zr tauS cert d f1 f0 = some B)
    (hf1 : ∀ x, b.Mem x → f1.Contains S ((s x).value head.t₀))
    (hf0 : ∀ x, b.Mem x → f0.Contains S ((s x).phase head.t₀)) :
    ∀ x, b.Mem x → DifferentiableWithinAt ℝ
      (fun x' => finitePart fun ε : ℝ => ∫ t in ε..(head.t₀ : ℝ),
        f.density x' d (l.at x') (s x') t) (pbox b) x := by
  have hr1 : (((head.rev.t₁ : ℚ) : ℝ)) = 1 - (head.t₀ : ℝ) := head.rev_t1
  have hrefl_y : ∀ x', (s x').refl.y (head.rev.t₁ : ℝ) = (s x').y head.t₀ := fun x' => by
    rw [SheetLift.refl_y, hr1, sub_sub_cancel]
  have hrefl_v : ∀ x', (s x').refl.value (head.rev.t₁ : ℝ) = (s x').value head.t₀ := fun x' => by
    rw [SheetLift.refl_value, hr1, sub_sub_cancel]
  have hrefl_p : ∀ x', (s x').refl.phase (head.rev.t₁ : ℝ) = (s x').phase head.t₀ := fun x' => by
    rw [SheetLift.refl_phase, hr1, sub_sub_cancel]
  have hB0 : ∃ B0, tailBall? S st f (b.toBalls S) l.rev ch head.rev zr tauS cert d f1 f0 = some B0 := by
    unfold headBall? at hB
    obtain ⟨B0, hB0, -⟩ := Option.map_eq_some_iff.1 hB
    exact ⟨B0, hB0⟩
  obtain ⟨B0, hB0⟩ := hB0
  have hx0 : ∀ x, b.Mem x → ∀ j, ((b.toBalls S) j).Contains S (x j) := fun x hx =>
    CertifiedParameters.toBalls_contains hS hx
  have hsh : ∀ x, b.Mem x → l.shape ≠ LegShape.ray := fun x hx =>
    (EndChart.tauStar?_sound hS (hx0 x hx) htd.2).2.2.1
  have hwin : ∀ x, b.Mem x → TailWin S f x l.rev head.rev (s x).refl ∧
      f1.Contains S ((s x).refl.value head.rev.t₁) ∧ f0.Contains S ((s x).refl.phase head.rev.t₁) :=
    fun x hx => start_refl_win (hsh x hx) hh01 hh0 hh1 (hadm x hx) (hdisc x hx) (hvc x hx) (hphc x hx)
      (hf1 x hx) (hf0 x hx)
  have hrefl_adm : ∀ x, b.Mem x → f.LiftAdmissible x (l.rev.at x) (s x).refl := fun x hx =>
    f.liftAdmissible_refl x l (hsh x hx) _ (hadm x hx)
  have hrefl_disc : ∀ x, b.Mem x → ∀ t ∈ Set.Ioo ((head.rev.t₀ : ℚ) : ℝ) (head.rev.t₁ : ℚ),
      head.rev.disc.Contains S ((s x).refl.y t) := fun x hx =>
    (start_reflect_data (S := S) f (hsh x hx) hh01 hh0 _ (hadm x hx) hh1 (hdisc x hx)).2.1
  have hrt01 : (head.rev.t₀ : ℝ) < head.rev.t₁ := by rw [head.rev_t0, head.rev_t1]; linarith
  have hrt1 : (head.rev.t₁ : ℝ) < 1 := by rw [hr1]; linarith
  have hmain := chart_end_differentiableWithinAt_win hS f st b htd hvalid hrt01 hrt1 htube d
    (fun x => (s x).refl) hrefl_adm hrefl_disc
    (fun x hx => (hyt x hx).congr (fun x' _ => hrefl_y x') (hrefl_y x))
    (fun x hx => (hut x hx).congr (fun x' _ => hrefl_v x') (hrefl_v x))
    (fun x hx => (hvt x hx).congr (fun x' _ => hrefl_p x') (hrefl_p x)) hB0 hwin
  have hfin := chart_end_hfin_win hS f st b htd htube d (fun x => (s x).refl) hB0 hwin
  have hEq : ∀ x', b.Mem x' →
      (finitePart fun ε : ℝ => ∫ t in ε..(head.t₀ : ℝ), f.density x' d (l.at x') (s x') t) =
        -finitePart (fun ε : ℝ => ∫ t in (head.rev.t₁ : ℝ)..(1 - ε),
          f.density x' d (l.rev.at x') (s x').refl t) := fun x' hx' => by
    obtain ⟨P, r, L, h⟩ := hfin x' hx'
    exact start_finitePart_eq_neg (EndChart.tauStar?_sound hS (hx0 x' hx') htd.2).2.2.2.2.1
      (hsh x' hx') h
  intro x hx
  exact (hmain x hx).neg.congr (fun x' hx' => hEq x' hx') (hEq x hx)

#print axioms start_finitePart_differentiableWithinAt

set_option maxHeartbeats 6400000 in
/-- THE JUNCTION VALUE `F'(t₀)` of a head is differentiable within the box. On the reversed leg the chart radius
`ρ` pulls `F'' dz` back to the Laurent family `lauG` (`chart_family`, `chord_pull_ode`), so
`F'(t₀) − F'(1 − (1 − t₀)ρ^e) = ∫_ρ^1 lauG`; as `ρ → 0` the left side tends to `F'(t₀) − a0` (continuity of
`F'` at the start), and the right side's expansion (`cum_exp`) has finite part `cumC … 0`; uniqueness of the finite
part gives `F'(t₀) = a0 + cumC … 0`, differentiable by `cumC_differentiableWithinAt`. -/
theorem start_junction_value {S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
    (b : CertifiedParameters n) {l : LegSpec n} {ch : EndChart n} {head : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (htd : TailData S ch l.rev (b.toBalls S) head.rev zr tauS)
    (hvalid : ch.valid S st f (b.toBalls S) cert head.rev zr tauS = true)
    (hh01 : (head.t₀ : ℝ) < head.t₁) (hh0 : 0 < (head.t₀ : ℝ)) (hh1 : (head.t₁ : ℝ) ≤ 1)
    (htube : krawczykDisc S f.poly (b.toBalls S)
      (l.rev.pieceBall S (b.toBalls S) head.rev.t₀ head.rev.t₁) head.rev.disc = true)
    (hsh : l.shape ≠ LegShape.ray) (s : (Fin n → ℝ) → SheetLift)
    (hadm : ∀ x, b.Mem x → f.LiftAdmissible x (l.at x) (s x))
    (hdisc : ∀ x, b.Mem x → ∀ t ∈ Set.Ioo (head.t₀ : ℝ) head.t₁, head.disc.Contains S ((s x).y t))
    (hvc : ∀ x, b.Mem x → ContinuousOn (s x).value (Set.Icc 0 (head.t₀ : ℝ)))
    (hphc : ∀ x, b.Mem x → ContinuousOn (s x).phase (Set.Ioc 0 (head.t₀ : ℝ)))
    (hyt : ∀ x, b.Mem x → ContinuousWithinAt (fun x' => (s x').y head.t₀) (pbox b) x)
    {a0 : (Fin n → ℝ) → ℂ} (ha0 : ∀ x, b.Mem x → (s x).value 0 = a0 x)
    (ha0d : ∀ x, b.Mem x → DifferentiableWithinAt ℝ a0 (pbox b) x) :
    ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').value head.t₀) (pbox b) x := by
  intro x₀ hx₀
  have hr1 : (((head.rev.t₁ : ℚ) : ℝ)) = 1 - (head.t₀ : ℝ) := head.rev_t1
  have hwin : ∀ x, b.Mem x → TailWin S f x l.rev head.rev (s x).refl := fun x hx =>
    headWin hsh hh01 hh0 hh1 (hadm x hx) (hdisc x hx) ((hvc x hx).mono Set.Ioc_subset_Icc_self) (hphc x hx)
  have ht1 : (head.rev.t₁ : ℝ) < 1 := (hwin x₀ hx₀).ht1
  have ht01 : (head.rev.t₀ : ℝ) < head.rev.t₁ := (hwin x₀ hx₀).ht01
  have hyc : ContinuousWithinAt (fun x => (s x).refl.y (head.rev.t₁ : ℝ)) (pbox b) x₀ := by
    have e1 : (fun x => (s x).refl.y (head.rev.t₁ : ℝ)) = fun x => (s x).y head.t₀ := by
      funext x
      show (s x).y (1 - (head.rev.t₁ : ℝ)) = _
      rw [hr1, sub_sub_cancel]
    rw [e1]; exact hyt x₀ hx₀
  obtain ⟨B, F, q, hBn, hBsub, hx0B, hFC, he, -, -, hG⟩ := chart_family hS f st b htd hvalid ht01 ht1 htube
    (fun x => (s x).refl) (fun x hx => (hwin x hx).hyc)
    (fun x hx t ht => ⟨(hwin x hx).hroot t ht, (hwin x hx).hPy t ht⟩) (fun x hx => (hwin x hx).hdisc) hx₀ hyc
  have hcpos : 0 < 1 - (head.rev.t₁ : ℝ) := by linarith
  have hct : 1 - (head.rev.t₁ : ℝ) = (head.t₀ : ℝ) := by rw [hr1]; ring
  have key : ∀ x ∈ B, (s x).value head.t₀ = a0 x + Eval.cumC F q 0 x 0 := by
    intro x hxB
    have hxb : b.Mem x := hBsub hxB
    have hxC : x ∈ F.C := by rw [hFC]; exact hxB
    obtain ⟨hψc, hψd, hψ1⟩ := chord_pull_ode he hcpos rfl ((hwin x hxb).hvc) ((hwin x hxb).hvd)
      (fun t ht => hG x hxB t ht)
    have hψ1' : (s x).refl.value (tOf ch.e (1 - (head.rev.t₁ : ℝ)) 1) = (s x).value head.t₀ := by
      rw [hψ1, SheetLift.refl_value, hr1, sub_sub_cancel]
    -- FTC on `[δ, 1]`
    have hftc : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ =
        (s x).value head.t₀ - (s x).refl.value (tOf ch.e (1 - (head.rev.t₁ : ℝ)) δ) := by
      intro δ hδ
      rw [← hψ1']
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ.2.le
        (hψc.mono (fun ρ hρ => ⟨lt_of_lt_of_le hδ.1 hρ.1, hρ.2⟩))
        (fun ρ hρ => hψd ρ ⟨lt_trans hδ.1 hρ.1, hρ.2⟩) ?_
      exact ((Eval.CircleFam.lauG_cont F q hxC).mono (fun ρ hρ => by
        rw [Set.uIcc_of_le hδ.2.le] at hρ; exact ⟨lt_of_lt_of_le hδ.1 hρ.1, hρ.2⟩)).intervalIntegrable
    -- the limit as `δ → 0⁺`
    have hlim : Filter.Tendsto (fun δ : ℝ => ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ) (𝓝[>] 0)
        (𝓝 ((s x).value head.t₀ - a0 x)) := by
      have hmap : Filter.Tendsto (fun δ : ℝ => 1 - tOf ch.e (1 - (head.rev.t₁ : ℝ)) δ) (𝓝[>] 0)
          (𝓝[Set.Icc 0 (head.t₀ : ℝ)] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have hc : Continuous (fun δ : ℝ => 1 - tOf ch.e (1 - (head.rev.t₁ : ℝ)) δ) :=
            continuous_const.sub (tOf_continuous _ _)
          have h0 : 1 - tOf ch.e (1 - (head.rev.t₁ : ℝ)) 0 = 0 := by
            simp [tOf, zero_pow he.ne']
          have := hc.tendsto 0
          rw [h0] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
          have hd : 1 - tOf ch.e (1 - (head.rev.t₁ : ℝ)) δ = (1 - (head.rev.t₁ : ℝ)) * δ ^ ch.e := by
            simp [tOf]
          rw [hd, hct]
          refine ⟨mul_nonneg hh0.le (pow_nonneg hδ.1.le _), ?_⟩
          have : δ ^ ch.e ≤ 1 := pow_le_one₀ hδ.1.le hδ.2.le
          nlinarith
      have hv0 : Filter.Tendsto (s x).value (𝓝[Set.Icc 0 (head.t₀ : ℝ)] 0) (𝓝 (a0 x)) := by
        rw [← ha0 x hxb]
        exact (hvc x hxb) 0 ⟨le_rfl, hh0.le⟩
      have hcomp := hv0.comp hmap
      have hsub := (tendsto_const_nhds (x := (s x).value head.t₀)).sub hcomp
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
      rw [hftc δ hδ, SheetLift.refl_value]
      rfl
    -- uniqueness of the finite part
    have hE := Eval.cum_exp F q 0 hxC
    obtain ⟨Q, hQ⟩ := Eval.exp_hasFinitePartLogE hE (by norm_num) (e := 1) one_pos (κ := 1) one_pos
      (I := fun δ : ℝ => ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ) (fun ε hε _ => by simp)
    have hL : HasFinitePartLogE 1 (fun δ : ℝ => ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ) []
        ((s x).value head.t₀ - a0 x) := ⟨by simp, by simpa using hlim⟩
    have hu := (hasFinitePartLogE_unique one_pos hQ hL).1
    simp only [Real.log_one, Complex.ofReal_zero, mul_zero, sub_zero] at hu
    rw [hu]; ring
  have hxC0 : x₀ ∈ F.C := by rw [hFC]; exact hx0B
  have hcum : DifferentiableWithinAt ℝ (fun y => Eval.cumC F q 0 y 0) B x₀ := by
    have := Eval.cumC_differentiableWithinAt F q 0 hxC0 0
    rwa [hFC] at this
  have hd : DifferentiableWithinAt ℝ (fun x => a0 x + Eval.cumC F q 0 x 0) B x₀ :=
    ((ha0d x₀ hx₀).mono hBsub).add hcum
  exact (hd.congr (fun x hx => key x hx) (key x₀ hx0B)).mono_of_mem_nhdsWithin hBn

#print axioms start_junction_value

set_option maxHeartbeats 6400000 in
/-- THE JUNCTION VALUE `F(t₀)` of a head is differentiable within the box, given that `F'(t₀)` is
(`start_junction_value`). On the reversed leg `∫_{1−t₀}^{1−ε} F'dz = F(ε) − F(t₀) → F(0) − F(t₀)` (continuity of
`F` at the start), so this convergent integral is its own finite part; `chord_end_phaseDerivative` makes that finite
part differentiable within the box. -/
theorem start_junction_phase {S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
    (b : CertifiedParameters n) {l : LegSpec n} {ch : EndChart n} {head : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (htd : TailData S ch l.rev (b.toBalls S) head.rev zr tauS)
    (hvalid : ch.valid S st f (b.toBalls S) cert head.rev zr tauS = true)
    (hh01 : (head.t₀ : ℝ) < head.t₁) (hh0 : 0 < (head.t₀ : ℝ)) (hh1 : (head.t₁ : ℝ) ≤ 1)
    (htube : krawczykDisc S f.poly (b.toBalls S)
      (l.rev.pieceBall S (b.toBalls S) head.rev.t₀ head.rev.t₁) head.rev.disc = true)
    (s : (Fin n → ℝ) → SheetLift)
    (hadm : ∀ x, b.Mem x → f.LiftAdmissible x (l.at x) (s x))
    (hdisc : ∀ x, b.Mem x → ∀ t ∈ Set.Ioo (head.t₀ : ℝ) head.t₁, head.disc.Contains S ((s x).y t))
    (hvc : ∀ x, b.Mem x → ContinuousOn (s x).value (Set.Icc 0 (head.t₀ : ℝ)))
    (hpc : ∀ x, b.Mem x → ContinuousOn (s x).phase (Set.Icc 0 (head.t₀ : ℝ)))
    (hyt : ∀ x, b.Mem x → ContinuousWithinAt (fun x' => (s x').y head.t₀) (pbox b) x)
    (hut : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').value head.t₀) (pbox b) x)
    {b0 : (Fin n → ℝ) → ℂ} (hb0 : ∀ x, b.Mem x → (s x).phase 0 = b0 x)
    (hb0d : ∀ x, b.Mem x → DifferentiableWithinAt ℝ b0 (pbox b) x) :
    ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').phase head.t₀) (pbox b) x := by
  intro x₀ hx₀
  have hr1 : (((head.rev.t₁ : ℚ) : ℝ)) = 1 - (head.t₀ : ℝ) := head.rev_t1
  have hx0 : ∀ x, b.Mem x → ∀ j, ((b.toBalls S) j).Contains S (x j) := fun x hx =>
    CertifiedParameters.toBalls_contains hS hx
  have hsh : ∀ x, b.Mem x → l.shape ≠ LegShape.ray := fun x hx =>
    (EndChart.tauStar?_sound hS (hx0 x hx) htd.2).2.2.1
  have hepos : 0 < ch.e := (EndChart.tauStar?_sound hS (hx0 x₀ hx₀) htd.2).2.2.2.2.1
  have hwin : ∀ x, b.Mem x → TailWin S f x l.rev head.rev (s x).refl := fun x hx =>
    headWin (hsh x hx) hh01 hh0 hh1 (hadm x hx) (hdisc x hx) ((hvc x hx).mono Set.Ioc_subset_Icc_self)
      ((hpc x hx).mono Set.Ioc_subset_Icc_self)
  have hrd := fun x (hx : b.Mem x) =>
    start_reflect_data (S := S) f (hsh x hx) hh01 hh0 (s x) (hadm x hx) hh1 (hdisc x hx)
  have hrefl_y : ∀ x', (s x').refl.y (head.rev.t₁ : ℝ) = (s x').y head.t₀ := fun x' => by
    show (s x').y (1 - (head.rev.t₁ : ℝ)) = _; rw [hr1, sub_sub_cancel]
  have hrefl_v : ∀ x', (s x').refl.value (head.rev.t₁ : ℝ) = (s x').value head.t₀ := fun x' => by
    rw [SheetLift.refl_value, hr1, sub_sub_cancel]
  -- the reversed integral converges to `F(0) − F(t₀)`
  have hfin : ∀ x, b.Mem x → HasFinitePartE ch.e (fun ε : ℝ => ∫ t in (head.rev.t₁ : ℝ)..(1 - ε),
      f.density x ClosedFormDifferential.phaseDerivative (l.rev.at x) (s x).refl t) 0 0
      (b0 x - (s x).phase head.t₀) := by
    intro x hx
    refine ⟨by simp, ?_⟩
    have hFTC : ∀ ε ∈ Set.Ioo (0 : ℝ) (head.t₀ : ℝ), ∫ t in (head.rev.t₁ : ℝ)..(1 - ε),
        f.density x ClosedFormDifferential.phaseDerivative (l.rev.at x) (s x).refl t =
        (s x).phase ε - (s x).phase head.t₀ := by
      intro ε hε
      have hle : (head.rev.t₁ : ℝ) ≤ 1 - ε := by rw [hr1]; linarith [hε.2]
      have hsub : Set.Icc (head.rev.t₁ : ℝ) (1 - ε) ⊆ Set.Ico (head.rev.t₁ : ℝ) 1 := fun t ht =>
        ⟨ht.1, by linarith [ht.2, hε.1]⟩
      have hvr : ContinuousOn (fun t => (s x).refl.value t * (l.rev.at x).velocity)
          (Set.Icc (head.rev.t₁ : ℝ) (1 - ε)) :=
        (((hwin x hx).hvc).mono hsub).mul continuousOn_const
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
        (((hwin x hx).hphc).mono hsub) (fun t ht => (hwin x hx).hphd t ⟨ht.1, by linarith [ht.2, hε.1]⟩)
        (hvr.intervalIntegrable_of_Icc hle)
      have e1 : (s x).refl.phase (1 - ε) = (s x).phase ε := by rw [SheetLift.refl_phase, sub_sub_cancel]
      have e2 : (s x).refl.phase (head.rev.t₁ : ℝ) = (s x).phase head.t₀ := by
        rw [SheetLift.refl_phase, hr1, sub_sub_cancel]
      rw [← e1, ← e2, ← h]
      rfl
    have hlim : Filter.Tendsto (s x).phase (𝓝[>] 0) (𝓝 (b0 x)) := by
      rw [← hb0 x hx]
      have hc := (hpc x hx) 0 ⟨le_rfl, hh0.le⟩
      exact hc.mono_of_mem_nhdsWithin (by
        filter_upwards [Ioo_mem_nhdsGT hh0] with t ht using ⟨ht.1.le, ht.2.le⟩)
    have hsub' := hlim.sub (tendsto_const_nhds (x := (s x).phase head.t₀))
    refine hsub'.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hh0] with ε hε
    rw [hFTC ε hε]
    simp
  have hmain := chord_end_phaseDerivative hS f st b htd hvalid (hrd x₀ hx₀).2.2.2.2 (hrd x₀ hx₀).2.2.1
    (hrd x₀ hx₀).2.2.2.1 htube (fun x => (s x).refl) (fun x hx => (hrd x hx).1) (fun x hx => (hrd x hx).2.1)
    (fun x hx => (hyt x hx).congr (fun x' _ => hrefl_y x') (hrefl_y x))
    (fun x hx => (hut x hx).congr (fun x' _ => hrefl_v x') (hrefl_v x))
    (fun x hx => ⟨0, 0, _, hfin x hx⟩) hx₀
  have hEq : ∀ x', b.Mem x' → (s x').phase head.t₀ = b0 x' - finitePart (fun ε : ℝ =>
      ∫ t in (head.rev.t₁ : ℝ)..(1 - ε),
        f.density x' ClosedFormDifferential.phaseDerivative (l.rev.at x') (s x').refl t) := fun x' hx' => by
    rw [finitePart_eqE hepos (hfin x' hx')]; ring
  exact ((hb0d x₀ hx₀).sub hmain).congr (fun x' hx' => hEq x' hx') (hEq x₀ hx₀)

#print axioms start_junction_phase

end End

/-! ## §D The route: identification, induction over the legs, assembly -/

section Route

variable {n : ℕ}

/-- The integral of the scored legs of the route (the first `pre` legs are the unscored start route): the
end-cut recursion `integralList` of Assemble on the scored lifts, so every scored leg but the last contributes
its full integral and the last one the finite part of its truncated integral (chartless: the full integral;
chart- or ray-ended: tube integral plus the finite part of the tail). -/
noncomputable def routeSum (f : CurveForm n) (d : ClosedFormDifferential) (pre : ℕ) (specs : List (LegSpec n))
    (ys : List (ℝ → ℂ)) (x : Fin n → ℝ) (c1 c0 : ℂ) : ℂ :=
  integralList f x d ((routeLifts f x specs ys c1 c0).drop pre)

theorem trackOne_trackLeg {n S : ℕ} {c : IntrinsicSolvedCurveData n} {st : Settings} {xs : Fin n → FBall}
    {cs : List Cluster} {RC : ℕ} {lp : Option ℕ} {isLast : Bool}
    {prev : Option (FBall × ClosedFormComplexExpr n)} {l : LegSpec n} {lt : LegTrack n}
    {nxt : Option (FBall × ClosedFormComplexExpr n)}
    (h : c.trackOne st S xs cs RC lp isLast prev l = some (lt, nxt)) :
    lt.spec = l ∧ (∃ init dEnd, trackLeg S st c.form.poly xs cs RC l init = some (lt.pieces, dEnd)) ∧
      piecesDenOk S c.form.secondDerivative xs l lt.pieces = true := by
  unfold IntrinsicSolvedCurveData.trackOne at h
  obtain ⟨⟨init, hd⟩, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨pieces, dEnd, htl, hspec, hpcs, -, hden, -⟩ := c.trackAfter_cases st h
  exact ⟨hspec, ⟨init, dEnd, by rw [hpcs]; exact htl⟩, by rw [hpcs]; exact hden⟩

theorem trackFrom_tubes {n S : ℕ} {c : IntrinsicSolvedCurveData n} {st : Settings} {xs : Fin n → FBall}
    {cs : List Cluster} {RC : ℕ} {lp : Option ℕ} :
    ∀ (legs : List (LegSpec n)) (prev : Option (FBall × ClosedFormComplexExpr n)) {tr : List (LegTrack n)},
      c.trackFrom st S xs cs RC lp prev legs = some tr →
      ∀ lt ∈ tr, (∀ pc ∈ lt.pieces,
        krawczykDisc S c.form.poly xs (lt.spec.pieceBall S xs pc.t₀ pc.t₁) pc.disc = true) ∧
        piecesDenOk S c.form.secondDerivative xs lt.spec lt.pieces = true := by
  intro legs
  induction legs with
  | nil =>
    intro prev tr h lt hlt
    simp only [IntrinsicSolvedCurveData.trackFrom, Option.some.injEq] at h
    subst h
    simp at hlt
  | cons l rest ih =>
    intro prev tr h lt hlt
    unfold IntrinsicSolvedCurveData.trackFrom at h
    obtain ⟨⟨lt0, nxt⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨tr', htr', rfl⟩ := Option.map_eq_some_iff.1 h2
    rcases List.mem_cons.1 hlt with rfl | hm
    · obtain ⟨hs, ⟨init, dEnd, htl⟩, hd⟩ := trackOne_trackLeg h1
      subst hs
      exact ⟨trackLeg_krawczyk_tube htl, hd⟩
    · exact ih nxt htr' lt hm


theorem trackRealisation_tubes {c : IntrinsicSolvedCurveData n} {st : Settings} {b : CertifiedParameters n}
    {cls : PeriodClass} {tr : List (LegTrack n)} (htr : c.trackRealisation st b cls = some tr) :
    ∀ lt ∈ tr, (∀ pc ∈ lt.pieces, krawczykDisc (scaleOf st.bits) c.form.poly (b.toBalls (scaleOf st.bits))
        (lt.spec.pieceBall (scaleOf st.bits) (b.toBalls (scaleOf st.bits)) pc.t₀ pc.t₁) pc.disc = true) ∧
      piecesDenOk (scaleOf st.bits) c.form.secondDerivative (b.toBalls (scaleOf st.bits)) lt.spec
        lt.pieces = true := by
  unfold IntrinsicSolvedCurveData.trackRealisation at htr
  dsimp only at htr
  split at htr
  · exact absurd htr (by simp)
  · exact trackFrom_tubes _ _ htr

theorem forall₂_drop_mem_left {α β : Type*} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ (k : ℕ) {p : α}, p ∈ l1.drop k →
      ∃ q ∈ l2.drop k, R p q
  | _, _, List.Forall₂.nil, k, p, hp => by simp at hp
  | _, _, List.Forall₂.cons hab hr, 0, p, hp => by
    simp only [List.drop_zero, List.mem_cons] at hp ⊢
    rcases hp with rfl | hp
    · exact ⟨_, Or.inl rfl, hab⟩
    · obtain ⟨q, hq, hR⟩ := forall₂_drop_mem_left hr 0 (by simpa using hp)
      exact ⟨q, Or.inr (by simpa using hq), hR⟩
  | _, _, List.Forall₂.cons hab hr, k + 1, p, hp => by
    simpa using forall₂_drop_mem_left hr k (by simpa using hp)

theorem forall₂_exists_of_mem {α β : Type*} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ {a : α}, a ∈ l1 → ∃ b ∈ l2, R a b
  | _, _, List.Forall₂.nil, a, ha => by simp at ha
  | _, _, List.Forall₂.cons hab hr, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, hR⟩ := forall₂_exists_of_mem hr ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, hR⟩

/-- A piece of the pointwise route lift has non-vanishing phase on the closed leg, given that the agreeing
piece of the realisation is `PhaseNonvanishing`. -/
theorem forall₂_imp_mem {α β : Type*} {R S : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → (∀ a ∈ l1, ∀ b, R a b → S a b) →
      List.Forall₂ S l1 l2
  | _, _, List.Forall₂.nil, _ => List.Forall₂.nil
  | _, _, List.Forall₂.cons h hr, hRS =>
    List.Forall₂.cons (hRS _ (List.mem_cons_self ..) _ h)
      (forall₂_imp_mem hr (fun a ha b hb => hRS a (List.mem_cons_of_mem _ ha) b hb))

theorem TrackRes.congr_icc {n S : ℕ} {P : CurvePoly n} {x : Fin n → ℝ} {l : LegSpec n} {tubes : List TubePiece}
    {a b : ℚ} {y yg : ℝ → ℂ} (h : TrackRes S P x l tubes a b y) (hg : ∀ t ∈ Set.Icc (a : ℝ) b, yg t = y t) :
    TrackRes S P x l tubes a b yg := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1.congr (fun t ht => hg t ht), fun t ht => by rw [hg t ht]; exact h2 t ht,
    fun pc hpc t ht => ?_, h4, fun t ht => h5 t ht, h6, h7, h8⟩
  have hsub : t ∈ Set.Icc (a : ℝ) b := by
    obtain ⟨ha, hb, hc⟩ := h4 pc hpc
    exact ⟨le_trans (by exact_mod_cast ha) ht.1, le_trans ht.2 (by exact_mod_cast hc)⟩
  rw [hg t hsub]
  exact h3 pc hpc t ht

/-- On `[0, endT]` the phase of a leg of the route does not vanish, from `PhaseGood`: the interior has no zero,
and the end limits are continuous values of the lift on `[0, endT]`. -/
theorem phase_Icc_of_good {S : ℕ} {f : CurveForm n} {x : Fin n → ℝ} {xs : Fin n → FBall} {lt : LegTrack n}
    {p : Leg × SheetLift} (hq : LegLiftOk S f x lt p) (hT : TailOk S f x xs lt p) (hg : PhaseGood p) :
    ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ), p.2.phase t ≠ 0 := by
  have hpos : (0 : ℝ) < lt.endT := by exact_mod_cast hq.endT_pos
  have hcP : ContinuousOn p.2.phase (Set.Icc 0 (lt.endT : ℝ)) := hq.contP
  have h0 : p.2.phase 0 ≠ 0 := by
    have hI2 : Set.Icc (0 : ℝ) lt.endT ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hpos) Set.Ioo_subset_Icc_self
    have hq0 := ((hcP 0 ⟨le_rfl, hpos.le⟩).tendsto).mono_left (nhdsWithin_le_iff.2 hI2)
    exact hg.2.1 _ hq0
  intro t ht
  rcases ht.1.eq_or_lt with h00 | h00
  · rw [← h00]; exact h0
  · rcases htl : lt.tail with _ | ⟨ch, tail, zr, tauS, cert⟩
    · have hE : (lt.endT : ℝ) = 1 := by rw [LegTrack.endT_none htl]; norm_num
      have hshape : p.1.shape ≠ LegShape.ray := by rw [hq.leg]; exact hq.shape htl
      have hint' : p.1.interior = Set.Ioo 0 1 := Leg.interior_of_ne_ray hshape
      rw [hE] at ht hcP
      rcases ht.2.eq_or_lt with h1 | h1
      · subst h1
        have hI2 : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
          Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Set.Ioo_subset_Icc_self
        have hq1 := ((hcP 1 ⟨zero_le_one, le_rfl⟩).tendsto).mono_left (nhdsWithin_le_iff.2 hI2)
        exact hg.2.2 _ hq1
      · exact hg.1 t (by rw [hint']; exact ⟨h00, h1⟩)
    · by_cases hr : lt.spec.shape = LegShape.ray
      · have hr' : p.1.shape = LegShape.ray := by rw [hq.leg]; exact hr
        have hint' : p.1.interior = Set.Ioi 0 := by simp only [Leg.interior, hr']
        exact hg.1 t (by rw [hint']; exact h00)
      · have hshape : p.1.shape ≠ LegShape.ray := by rw [hq.leg]; exact hr
        have hint' : p.1.interior = Set.Ioo 0 1 := Leg.interior_of_ne_ray hshape
        obtain ⟨-, -, hw, -⟩ := (hT.1 ch tail zr tauS cert htl).1 hr
        have hE : (lt.endT : ℝ) = tail.t₁ := by rw [LegTrack.endT_some htl]
        rw [hE] at ht
        exact hg.1 t (by rw [hint']; exact ⟨h00, lt_of_le_of_lt ht.2 hw.ht1⟩)

theorem forall₂_phase_Icc {S : ℕ} {f : CurveForm n} {x : Fin n → ℝ} {xs : Fin n → FBall} :
    ∀ {tr : List (LegTrack n)} {ps : List (Leg × SheetLift)}, List.Forall₂ (LegLiftOk S f x) tr ps →
      List.Forall₂ (TailOk S f x xs) tr ps → (∀ p ∈ ps, PhaseGood p) →
      List.Forall₂ (fun lt p => ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ), p.2.phase t ≠ 0) tr ps
  | _, _, List.Forall₂.nil, _, _ => List.Forall₂.nil
  | _, _, List.Forall₂.cons h1 r1, h2, hg => by
    cases h2 with
    | cons h2 r2 =>
      exact List.Forall₂.cons (phase_Icc_of_good h1 h2 (hg _ (List.mem_cons_self ..)))
        (forall₂_phase_Icc r1 r2 (fun p hp => hg p (List.mem_cons_of_mem _ hp)))

/-- For `d = dF / F` the computed check gives `PhaseGood` of every lift of a route package (the fold of the
route check, `integralFold_sound`). -/
theorem route_phaseGood {c : IntrinsicSolvedCurveData n} {st : Settings} {b : CertifiedParameters n}
    {cls : PeriodClass} {tr : List (LegTrack n)} (htr : c.trackRealisation st b cls = some tr)
    {d : ClosedFormDifferential} (hph : phaseCheck c b st cls d = true)
    (hd : d = ClosedFormDifferential.logarithmicPhaseDerivative) {x : Fin n → ℝ} (hx : b.Mem x)
    {ps : List (Leg × SheetLift)} (hpk : RoutePackage (scaleOf st.bits) st c b tr x ps) :
    ∀ p ∈ ps, PhaseGood p := by
  have hS := scaleOf_pos st.bits
  obtain ⟨hTL, -⟩ := trackRealisation_tails rfl htr
  unfold phaseCheck at hph
  obtain ⟨I0, hI⟩ := Option.isSome_iff_exists.1 hph
  obtain ⟨tr0, htr0, hI'⟩ := Option.bind_eq_some_iff.1 hI
  have htr0' : tr0 = tr := Option.some.inj (htr0.symm.trans htr)
  rw [htr0'] at hI'
  obtain ⟨out, hout, -⟩ := trackIntegral?_eq_some hI'
  obtain ⟨hF, hT, hchain, hhead⟩ := hpk
  exact (integralFold_sound hS c st b hx _ (c.startRoute cls).length d hF hT hTL 0 FBall.zero _ _ 0
    hchain hhead (FBall.zero_sound _) hout).2.1 hd

/-- The identification at one point `x` of the box: a family of roots `ys` with `TrackRes` on `[0, endT]`, the route
package of the pointwise lifts `routeLifts`, and the realisation integral as the end-cut recursion `routeSum`
(`Realisation.integral_eq_list`, `realisation_unique`, `Realisation.integral_congr`). -/
theorem route_per_x {c : IntrinsicSolvedCurveData n} {st : Settings} {b : CertifiedParameters n}
    {cls : PeriodClass} {tr : List (LegTrack n)} (htr : c.trackRealisation st b cls = some tr)
    (hnh : ∀ lt ∈ tr, lt.head = none) {x : Fin n → ℝ} (hx : b.Mem x) :
    ∃ ys : List (ℝ → ℂ),
      List.Forall₂ (fun lt y => TrackRes (scaleOf st.bits) c.form.poly x lt.spec lt.pieces 0 lt.endT y) tr ys ∧
      RoutePackage (scaleOf st.bits) st c b tr x
        (routeLifts c.form x (tr.map LegTrack.spec) ys (c.startFprime x) (c.startF x)) ∧
      ∀ d : ClosedFormDifferential,
        (d = ClosedFormDifferential.logarithmicPhaseDerivative → phaseCheck c b st cls d = true) →
        (c.realisation x (LegChoice.ofBox c b) cls).integral c.form x d =
          routeSum c.form d (c.startRoute cls).length (tr.map LegTrack.spec) ys x
            (c.startFprime x) (c.startF x) := by
  have hS := scaleOf_pos st.bits
  have hxs := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨ps, hF, hchain, hstart, hR, hsimple, hsel, ys, hys0, hps, -, -, -, -, hT, hTL⟩ :=
    c.trackRealisation_realises st b cls htr hx
  have hys : List.Forall₂ (fun lt y => TrackRes (scaleOf st.bits) c.form.poly x lt.spec lt.pieces 0 lt.endT y)
      tr ys :=
    forall₂_imp_mem (forall₂_trackRes_zero hys0 hnh) (fun lt hlt yg ⟨y', hy', hag⟩ =>
      TrackRes.congr_icc hy' (fun t ht => hag t (by simpa using ht)))
  have hR' : c.IsRealisation x (LegChoice.ofBox c b) cls (c.realisation x (LegChoice.ofBox c b) cls) :=
    Classical.epsilon_spec ⟨_, hR⟩
  have hpk : RoutePackage (scaleOf st.bits) st c b tr x ps := by
    refine ⟨hF, hT, hchain, ?_⟩
    intro p hp
    obtain ⟨h1, h2⟩ := hstart p hp
    rw [h1, h2]
    exact ⟨ConstantSpec.evalBall_sound hS _ _ _ hxs, ConstantSpec.evalBall_sound hS _ _ _ hxs⟩
  refine ⟨ys, hys, by rw [← hps hnh]; exact hpk, fun d hphd => ?_⟩
  · -- the start of the first scored leg is regular (proved from the check), so the start-cut integral is the plain one
    have hreg : (⟨ps, (c.startRoute cls).length⟩ : Realisation).StartRegular c.form x d :=
      startRegular_of_route c.form x d hF hT hTL
        (fun hd => route_phaseGood htr (hphd hd) hd hx hpk) _
    have hint : (c.realisation x (LegChoice.ofBox c b) cls).integral c.form x d =
        (⟨ps, (c.startRoute cls).length⟩ : Realisation).integral c.form x d := by
      by_cases hps0 : ps = []
      · subst hps0
        have hnil : (c.realisation x (LegChoice.ofBox c b) cls).pieces = [] := by
          have := hR'.1.trans hR.1.symm
          simpa using this
        rw [Realisation.integral_of_scored_nil c.form x _ d (by simp [Realisation.scored, hnil]),
          Realisation.integral_of_scored_nil c.form x _ d (by simp [Realisation.scored])]
      · obtain ⟨hag, hpl⟩ :=
          c.realisation_unique_sheet x (LegChoice.ofBox c b) cls _ _ hR hR' hsimple.1 hsimple.2 (hsel hps0)
        exact (Realisation.integral_congr c.form x d hpl hag).symm
    rw [hint, Realisation.integral_eq_list c.form x d _ hreg]
    have hsc : (⟨ps, (c.startRoute cls).length⟩ : Realisation).scored =
        ps.drop (c.startRoute cls).length := rfl
    rw [hsc]
    unfold routeSum
    rw [hps hnh]

/-- A ROUTE WITH A HEAD at one `x` of the box (`tr = lt₁ :: rest`, `lt₁` has a head): the first lift is the head lift
`liftHead` of the glued root `yg` (anchored at `t₀`, start constants `startFprime`, `startF`), the rest are the
`routeLifts` of tracked roots from its end values, and the realisation integral is the plain list integral of the
scored pieces (`Realisation.integral_eq_list`; the start of the first scored leg is regular, `startRegular_of_route`). -/
theorem route_head_per_x {c : IntrinsicSolvedCurveData n} {st : Settings} {b : CertifiedParameters n}
    {cls : PeriodClass} {lt₁ : LegTrack n} {rest : List (LegTrack n)}
    (htr : c.trackRealisation st b cls = some (lt₁ :: rest)) {x : Fin n → ℝ} (hx : b.Mem x) :
    ∃ (yg : ℝ → ℂ) (H : SheetLift) (ysR : List (ℝ → ℂ)),
      (∀ ch hd zr tauS cert, lt₁.head = some (ch, hd, zr, tauS, cert) →
        ∃ v₀, H = liftHead c.form x (lt₁.spec.at x) yg hd.t₀ v₀ (c.startFprime x) (c.startF x)) ∧
      (∃ y, TrackRes (scaleOf st.bits) c.form.poly x lt₁.spec lt₁.pieces lt₁.startT lt₁.endT y ∧
        ∀ t ∈ Set.Icc (lt₁.startT : ℝ) (lt₁.endT : ℝ), yg t = y t) ∧
      (∃ y, c.HeadFacts st (scaleOf st.bits) (b.toBalls (scaleOf st.bits)) x lt₁ y) ∧
      H.value 0 = c.startFprime x ∧ H.phase 0 = c.startF x ∧
      (∀ lt ∈ rest, lt.head = none) ∧
      List.Forall₂ (fun lt y => TrackRes (scaleOf st.bits) c.form.poly x lt.spec lt.pieces 0 lt.endT y) rest ysR ∧
      RoutePackage (scaleOf st.bits) st c b (lt₁ :: rest) x
        ((lt₁.spec.at x, H) :: routeLifts c.form x (rest.map LegTrack.spec) ysR (H.value 1) (H.phase 1)) ∧
      ∀ d : ClosedFormDifferential,
        (d = ClosedFormDifferential.logarithmicPhaseDerivative → phaseCheck c b st cls d = true) →
        (c.realisation x (LegChoice.ofBox c b) cls).integral c.form x d =
          integralList c.form x d (((lt₁.spec.at x, H) ::
            routeLifts c.form x (rest.map LegTrack.spec) ysR (H.value 1) (H.phase 1)).drop
              (c.startRoute cls).length) := by
  have hS := scaleOf_pos st.bits
  have hxs := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨ps, hF, hchain, hstart, hR, hsimple, hsel, ys, hys0, -, hpt, hpH, hHF, hC2, hT, hTL⟩ :=
    c.trackRealisation_realises st b cls htr hx
  obtain ⟨p₁, ps', rfl⟩ : ∃ p₁ ps', ps = p₁ :: ps' := by
    cases hF with
    | cons h _ => exact ⟨_, _, rfl⟩
  obtain ⟨yg, ysR, rfl⟩ : ∃ yg ysR, ys = yg :: ysR := by
    cases hys0 with
    | cons h _ => exact ⟨_, _, rfl⟩
  have hL1 : LegLiftOk (scaleOf st.bits) c.form x lt₁ p₁ := (List.forall₂_cons.1 hF).1
  have hleg : p₁.1 = lt₁.spec.at x := hL1.leg
  obtain ⟨⟨y1, hy1, hag1⟩, hysR0⟩ := List.forall₂_cons.1 hys0
  have hrest : ∀ lt ∈ rest, lt.head = none := fun lt hlt => hC2 lt (by simpa using hlt)
  have hysR : List.Forall₂ (fun lt y => TrackRes (scaleOf st.bits) c.form.poly x lt.spec lt.pieces 0 lt.endT y)
      rest ysR :=
    forall₂_imp_mem (forall₂_trackRes_zero hysR0 hrest) (fun lt hlt yg' ⟨y', hy', hag⟩ =>
      TrackRes.congr_icc hy' (fun t ht => hag t (by simpa using ht)))
  have hps' : ps' = routeLifts c.form x (rest.map LegTrack.spec) ysR (p₁.2.value 1) (p₁.2.phase 1) := by
    have := hpt p₁ (by simp)
    simpa using this
  have hp₁ : p₁ = (lt₁.spec.at x, p₁.2) := by rw [← hleg]
  have hR' : c.IsRealisation x (LegChoice.ofBox c b) cls (c.realisation x (LegChoice.ofBox c b) cls) :=
    Classical.epsilon_spec ⟨_, hR⟩
  have hpk : RoutePackage (scaleOf st.bits) st c b (lt₁ :: rest) x (p₁ :: ps') := by
    refine ⟨hF, hT, hchain, ?_⟩
    intro p hp
    obtain ⟨h1, h2⟩ := hstart p hp
    rw [h1, h2]
    exact ⟨ConstantSpec.evalBall_sound hS _ _ _ hxs, ConstantSpec.evalBall_sound hS _ _ _ hxs⟩
  obtain ⟨hv0, hp0⟩ := hstart p₁ (by simp)
  have hpsEq : p₁ :: ps' = (lt₁.spec.at x, p₁.2) ::
      routeLifts c.form x (rest.map LegTrack.spec) ysR (p₁.2.value 1) (p₁.2.phase 1) := by
    rw [← hps', ← hp₁]
  refine ⟨yg, p₁.2, ysR, fun ch hd zr tauS cert hh => hpH p₁ (by simp) lt₁ (by simp) yg (by simp) ch hd zr
    tauS cert hh, ⟨y1, hy1, hag1⟩, hHF lt₁ (by simp), hv0, hp0, hrest, hysR, by rw [← hpsEq]; exact hpk,
    fun d hphd => ?_⟩
  · have hreg : (⟨p₁ :: ps', (c.startRoute cls).length⟩ : Realisation).StartRegular c.form x d :=
      startRegular_of_route c.form x d hF hT hTL
        (fun hd => route_phaseGood htr (hphd hd) hd hx hpk) _
    have hint : (c.realisation x (LegChoice.ofBox c b) cls).integral c.form x d =
        (⟨p₁ :: ps', (c.startRoute cls).length⟩ : Realisation).integral c.form x d := by
      obtain ⟨hag, hpl⟩ :=
        c.realisation_unique_sheet x (LegChoice.ofBox c b) cls _ _ hR hR' hsimple.1 hsimple.2 (hsel (by simp))
      exact (Realisation.integral_congr c.form x d hpl hag).symm
    rw [hint, Realisation.integral_eq_list c.form x d _ hreg]
    have hsc : (⟨p₁ :: ps', (c.startRoute cls).length⟩ : Realisation).scored =
        (p₁ :: ps').drop (c.startRoute cls).length := rfl
    rw [hsc, hpsEq]

theorem exists_family {X β : Type*} [Inhabited β] :
    ∀ (m : ℕ) (L : X → List β), (∀ x, (L x).length = m) →
      ∃ ys : List (X → β), ∀ x, ys.map (fun y => y x) = L x
  | 0, L, h => ⟨[], fun x => by simp [List.length_eq_zero_iff.1 (h x)]⟩
  | m + 1, L, h => by
    obtain ⟨ys', hys'⟩ := exists_family m (fun x => (L x).tail) (fun x => by simp [h x])
    refine ⟨(fun x => (L x).headI) :: ys', fun x => ?_⟩
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_length_eq_add_one (h x)
    have := hys' x
    simp only [hl, List.tail_cons] at this
    simp [hl, this]

theorem forall₂_tubeLeg {S : ℕ} {f : CurveForm n} {b : CertifiedParameters n} {x0 : Fin n → ℝ}
    (hx0 : b.Mem x0) :
    ∀ (tr : List (LegTrack n)) (ys : List ((Fin n → ℝ) → ℝ → ℂ)),
      (∀ lt ∈ tr, (∀ pc ∈ lt.pieces,
          krawczykDisc S f.poly (b.toBalls S) (lt.spec.pieceBall S (b.toBalls S) pc.t₀ pc.t₁) pc.disc = true) ∧
        piecesDenOk S f.secondDerivative (b.toBalls S) lt.spec lt.pieces = true ∧
        (lt.tail = none → lt.spec.shape ≠ LegShape.ray) ∧ (0 : ℚ) ≤ lt.endT) →
      (∀ x, b.Mem x → List.Forall₂ (fun lt y => TrackRes S f.poly x lt.spec lt.pieces 0 lt.endT y) tr
        (ys.map fun y => y x)) →
      List.Forall₂ (TubeLeg S f b) tr ys
  | [], ys, _, h => by
    have := h x0 hx0
    cases ys with
    | nil => exact List.Forall₂.nil
    | cons y ys' => simp at this
  | lt :: tr', ys, hs, h => by
    cases ys with
    | nil =>
      have := h x0 hx0
      simp at this
    | cons y ys' =>
      refine List.Forall₂.cons ?_ (forall₂_tubeLeg hx0 tr' ys' (fun l hl => hs l (List.mem_cons_of_mem _ hl))
        (fun x hx => ?_))
      · obtain ⟨hk, hd, hsh, hnn⟩ := hs lt (List.mem_cons_self ..)
        exact ⟨hk, hd, hsh, hnn, fun x hx => by
          have := h x hx
          simp only [List.map_cons, List.forall₂_cons] at this
          exact this.1⟩
      · have := h x hx
        simp only [List.map_cons, List.forall₂_cons] at this
        exact this.2

/-- IDENTIFICATION (replaces the "box-wide x-uniform realisation" of NOTES-pw Group A (t18) item 1). For a
tracked route there are families of roots `ys` (one per leg, one `TrackRes` on `[0, endT]` per `x` in the box,
chained by the end disc of the previous leg) such that, on the box, `realisation` is the concrete `routeLifts`
family: by `trackRealisation_realises`, `realisation_unique` (hypotheses supplied by the same theorem) and
`Realisation.integral_congr`; the realisation integral is the end-cut recursion `routeSum`
(`Realisation.integral_eq_list`). The route package at every `x` is exported for the tail facts. -/
theorem route_tube_families {c : IntrinsicSolvedCurveData n} {st : Settings} {b : CertifiedParameters n}
    {cls : PeriodClass} {tr : List (LegTrack n)} (htr : c.trackRealisation st b cls = some tr)
    (hnh : ∀ lt ∈ tr, lt.head = none) (hx0 : ∃ x, b.Mem x) :
    ∃ ys : List ((Fin n → ℝ) → ℝ → ℂ),
      List.Forall₂ (TubeLeg (scaleOf st.bits) c.form b) tr ys ∧
      (∀ x, b.Mem x → RoutePackage (scaleOf st.bits) st c b tr x
        (routeLifts c.form x (tr.map LegTrack.spec) (ys.map fun y => y x) (c.startFprime x) (c.startF x))) ∧
      (∀ x, b.Mem x → ∀ d : ClosedFormDifferential,
        (d = ClosedFormDifferential.logarithmicPhaseDerivative → phaseCheck c b st cls d = true) →
        (c.realisation x (LegChoice.ofBox c b) cls).integral c.form x d =
          routeSum c.form d (c.startRoute cls).length (tr.map LegTrack.spec) (ys.map fun y => y x) x
            (c.startFprime x) (c.startF x)) := by
  classical
  obtain ⟨x0, hx0'⟩ := hx0
  have hper : ∀ x, ∃ Y : List (ℝ → ℂ), b.Mem x →
      (List.Forall₂ (fun lt y => TrackRes (scaleOf st.bits) c.form.poly x lt.spec lt.pieces 0 lt.endT y) tr Y ∧
      RoutePackage (scaleOf st.bits) st c b tr x
        (routeLifts c.form x (tr.map LegTrack.spec) Y (c.startFprime x) (c.startF x)) ∧
      ∀ d : ClosedFormDifferential,
        (d = ClosedFormDifferential.logarithmicPhaseDerivative → phaseCheck c b st cls d = true) →
        (c.realisation x (LegChoice.ofBox c b) cls).integral c.form x d =
          routeSum c.form d (c.startRoute cls).length (tr.map LegTrack.spec) Y x
            (c.startFprime x) (c.startF x)) := by
    intro x
    by_cases hx : b.Mem x
    · obtain ⟨ys, h⟩ := route_per_x htr hnh hx
      exact ⟨ys, fun _ => h⟩
    · exact ⟨[], fun h => absurd h hx⟩
  choose Yx hYx using hper
  let L : (Fin n → ℝ) → List (ℝ → ℂ) :=
    fun x => if b.Mem x then Yx x else tr.map fun _ => fun _ => 0
  have hL : ∀ x, (L x).length = tr.length := fun x => by
    by_cases hx : b.Mem x
    · simp only [L, if_pos hx]; exact (hYx x hx).1.length_eq.symm
    · simp [L, if_neg hx]
  obtain ⟨ys, hys⟩ := exists_family tr.length L hL
  have hmap : ∀ x, b.Mem x → ys.map (fun y => y x) = Yx x := fun x hx => by
    rw [hys x]; simp [L, hx]
  have htubes := trackRealisation_tubes htr
  have hstat : ∀ lt ∈ tr, (∀ pc ∈ lt.pieces,
      krawczykDisc (scaleOf st.bits) c.form.poly (b.toBalls (scaleOf st.bits))
        (lt.spec.pieceBall (scaleOf st.bits) (b.toBalls (scaleOf st.bits)) pc.t₀ pc.t₁) pc.disc = true) ∧
      piecesDenOk (scaleOf st.bits) c.form.secondDerivative (b.toBalls (scaleOf st.bits)) lt.spec
        lt.pieces = true ∧ (lt.tail = none → lt.spec.shape ≠ LegShape.ray) ∧ (0 : ℚ) ≤ lt.endT := by
    intro lt hlt
    obtain ⟨ps, hF, -⟩ := c.trackRealisation_realises st b cls htr hx0'
    obtain ⟨hk, hd⟩ := htubes lt hlt
    obtain ⟨p, -, hok⟩ := forall₂_exists_of_mem hF hlt
    exact ⟨hk, hd, hok.shape, hok.endT_pos.le⟩
  refine ⟨ys, forall₂_tubeLeg hx0' tr ys hstat (fun x hx => ?_), fun x hx => ?_, fun x hx d hphd => ?_⟩
  · rw [hmap x hx]; exact (hYx x hx).1
  · rw [hmap x hx]; exact (hYx x hx).2.1
  · rw [hmap x hx]; exact (hYx x hx).2.2 d hphd

/-- FAMILIES FOR A ROUTE WITH A HEAD (`tr = lt₁ :: rest`, `lt₁` has the head `hd`): the glued roots `YG x` and the
junction values `V x` of the head lift `liftHead … (YG x) hd.t₀ (V x) a0 b0`, and tube families of the rest (no head,
anchored at `0`), with, at every `x` of the box, the route package and the integral identity of `route_head_per_x`. -/
theorem route_head_families {c : IntrinsicSolvedCurveData n} {st : Settings} {b : CertifiedParameters n}
    {cls : PeriodClass} {lt₁ : LegTrack n} {rest : List (LegTrack n)}
    (htr : c.trackRealisation st b cls = some (lt₁ :: rest)) {ch : EndChart n} {hd : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (hh : lt₁.head = some (ch, hd, zr, tauS, cert)) (hx0 : ∃ x, b.Mem x) :
    ∃ (YG : (Fin n → ℝ) → ℝ → ℂ) (V : (Fin n → ℝ) → ℂ) (ysR : List ((Fin n → ℝ) → ℝ → ℂ)),
      List.Forall₂ (TubeLeg (scaleOf st.bits) c.form b) rest ysR ∧
      ∀ x, b.Mem x →
        (∃ y, TrackRes (scaleOf st.bits) c.form.poly x lt₁.spec lt₁.pieces lt₁.startT lt₁.endT y ∧
          ∀ t ∈ Set.Icc (lt₁.startT : ℝ) (lt₁.endT : ℝ), YG x t = y t) ∧
        (∃ y, c.HeadFacts st (scaleOf st.bits) (b.toBalls (scaleOf st.bits)) x lt₁ y) ∧
        RoutePackage (scaleOf st.bits) st c b (lt₁ :: rest) x
          ((lt₁.spec.at x, liftHead c.form x (lt₁.spec.at x) (YG x) hd.t₀ (V x) (c.startFprime x) (c.startF x)) ::
            routeLifts c.form x (rest.map LegTrack.spec) (ysR.map fun y => y x)
              ((liftHead c.form x (lt₁.spec.at x) (YG x) hd.t₀ (V x) (c.startFprime x) (c.startF x)).value 1)
              ((liftHead c.form x (lt₁.spec.at x) (YG x) hd.t₀ (V x) (c.startFprime x) (c.startF x)).phase 1)) ∧
        ∀ d : ClosedFormDifferential,
          (d = ClosedFormDifferential.logarithmicPhaseDerivative → phaseCheck c b st cls d = true) →
          (c.realisation x (LegChoice.ofBox c b) cls).integral c.form x d =
            integralList c.form x d (((lt₁.spec.at x,
              liftHead c.form x (lt₁.spec.at x) (YG x) hd.t₀ (V x) (c.startFprime x) (c.startF x)) ::
              routeLifts c.form x (rest.map LegTrack.spec) (ysR.map fun y => y x)
                ((liftHead c.form x (lt₁.spec.at x) (YG x) hd.t₀ (V x) (c.startFprime x) (c.startF x)).value 1)
                ((liftHead c.form x (lt₁.spec.at x) (YG x) hd.t₀ (V x) (c.startFprime x) (c.startF x)).phase 1)).drop
                  (c.startRoute cls).length) := by
  classical
  obtain ⟨x0, hx0'⟩ := hx0
  have hper : ∀ x, ∃ (yg : ℝ → ℂ) (v₀ : ℂ) (Ys : List (ℝ → ℂ)), b.Mem x →
      (∃ y, TrackRes (scaleOf st.bits) c.form.poly x lt₁.spec lt₁.pieces lt₁.startT lt₁.endT y ∧
        ∀ t ∈ Set.Icc (lt₁.startT : ℝ) (lt₁.endT : ℝ), yg t = y t) ∧
      (∃ y, c.HeadFacts st (scaleOf st.bits) (b.toBalls (scaleOf st.bits)) x lt₁ y) ∧
      List.Forall₂ (fun lt y => TrackRes (scaleOf st.bits) c.form.poly x lt.spec lt.pieces 0 lt.endT y) rest Ys ∧
      RoutePackage (scaleOf st.bits) st c b (lt₁ :: rest) x
        ((lt₁.spec.at x, liftHead c.form x (lt₁.spec.at x) yg hd.t₀ v₀ (c.startFprime x) (c.startF x)) ::
          routeLifts c.form x (rest.map LegTrack.spec) Ys
            ((liftHead c.form x (lt₁.spec.at x) yg hd.t₀ v₀ (c.startFprime x) (c.startF x)).value 1)
            ((liftHead c.form x (lt₁.spec.at x) yg hd.t₀ v₀ (c.startFprime x) (c.startF x)).phase 1)) ∧
      ∀ d : ClosedFormDifferential,
        (d = ClosedFormDifferential.logarithmicPhaseDerivative → phaseCheck c b st cls d = true) →
        (c.realisation x (LegChoice.ofBox c b) cls).integral c.form x d =
          integralList c.form x d (((lt₁.spec.at x,
            liftHead c.form x (lt₁.spec.at x) yg hd.t₀ v₀ (c.startFprime x) (c.startF x)) ::
            routeLifts c.form x (rest.map LegTrack.spec) Ys
              ((liftHead c.form x (lt₁.spec.at x) yg hd.t₀ v₀ (c.startFprime x) (c.startF x)).value 1)
              ((liftHead c.form x (lt₁.spec.at x) yg hd.t₀ v₀ (c.startFprime x) (c.startF x)).phase 1)).drop
                (c.startRoute cls).length) := by
    intro x
    by_cases hx : b.Mem x
    · obtain ⟨yg, H, Ys, hHf, hyg, hHF, -, -, -, hYs, hpk, hint⟩ := route_head_per_x htr hx
      obtain ⟨v₀, rfl⟩ := hHf ch hd zr tauS cert hh
      exact ⟨yg, v₀, Ys, fun _ => ⟨hyg, hHF, hYs, hpk, hint⟩⟩
    · exact ⟨fun _ => 0, 0, [], fun h => absurd h hx⟩
  choose YG V Yx hYx using hper
  let L : (Fin n → ℝ) → List (ℝ → ℂ) :=
    fun x => if b.Mem x then Yx x else rest.map fun _ => fun _ => 0
  have hL : ∀ x, (L x).length = rest.length := fun x => by
    by_cases hx : b.Mem x
    · simp only [L, if_pos hx]; exact (hYx x hx).2.2.1.length_eq.symm
    · simp [L, if_neg hx]
  obtain ⟨ysR, hysR⟩ := exists_family rest.length L hL
  have hmap : ∀ x, b.Mem x → ysR.map (fun y => y x) = Yx x := fun x hx => by
    rw [hysR x]; simp [L, hx]
  have htubes := trackRealisation_tubes htr
  have hstat : ∀ lt ∈ rest, (∀ pc ∈ lt.pieces,
      krawczykDisc (scaleOf st.bits) c.form.poly (b.toBalls (scaleOf st.bits))
        (lt.spec.pieceBall (scaleOf st.bits) (b.toBalls (scaleOf st.bits)) pc.t₀ pc.t₁) pc.disc = true) ∧
      piecesDenOk (scaleOf st.bits) c.form.secondDerivative (b.toBalls (scaleOf st.bits)) lt.spec
        lt.pieces = true ∧ (lt.tail = none → lt.spec.shape ≠ LegShape.ray) ∧ (0 : ℚ) ≤ lt.endT := by
    intro lt hlt
    have hlt' : lt ∈ lt₁ :: rest := List.mem_cons_of_mem _ hlt
    obtain ⟨ps, hF, -⟩ := c.trackRealisation_realises st b cls htr hx0'
    obtain ⟨hk, hd'⟩ := htubes lt hlt'
    obtain ⟨p, -, hok⟩ := forall₂_exists_of_mem hF hlt'
    exact ⟨hk, hd', hok.shape, hok.endT_pos.le⟩
  refine ⟨YG, V, ysR, forall₂_tubeLeg hx0' rest ysR hstat (fun x hx => ?_), fun x hx =>
    ⟨(hYx x hx).1, (hYx x hx).2.1, ?_, fun d hphd => ?_⟩⟩
  · rw [hmap x hx]; exact (hYx x hx).2.2.1
  · rw [hmap x hx]; exact (hYx x hx).2.2.2.1
  · rw [hmap x hx]; exact (hYx x hx).2.2.2.2 d hphd

/-- THE HEAD BALLS OF THE ROUTE CHECK: the passed fold of `phaseCheck` computed the head constants of the first leg
(`headConsts?` from the start constant balls). -/
theorem route_head_balls {c : IntrinsicSolvedCurveData n} {st : Settings} {b : CertifiedParameters n}
    {cls : PeriodClass} {lt₁ : LegTrack n} {rest : List (LegTrack n)}
    (htr : c.trackRealisation st b cls = some (lt₁ :: rest)) (d : ClosedFormDifferential)
    (hph : phaseCheck c b st cls d = true) :
    ∃ g1 g0 Bh, headConsts? (scaleOf st.bits) st c.form (b.toBalls (scaleOf st.bits)) lt₁ d
      (c.form.derivativeConstant.evalBall (scaleOf st.bits) st.newtonIters st.taylorTerms (b.toBalls (scaleOf st.bits)))
      (c.form.phaseConstant.evalBall (scaleOf st.bits) st.newtonIters st.taylorTerms (b.toBalls (scaleOf st.bits))) =
        some (g1, g0, Bh) := by
  unfold phaseCheck at hph
  obtain ⟨I0, hI⟩ := Option.isSome_iff_exists.1 hph
  obtain ⟨tr0, htr0, hI'⟩ := Option.bind_eq_some_iff.1 hI
  have htr0' : tr0 = lt₁ :: rest := Option.some.inj (htr0.symm.trans htr)
  rw [htr0'] at hI'
  obtain ⟨out, hout, -⟩ := trackIntegral?_eq_some hI'
  rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.foldl_cons] at hout
  set S := scaleOf st.bits
  set xs := b.toBalls S
  set cs := clustersOf S st xs (singularW c.form.poly c.form.secondDerivative)
  set f1 := c.form.derivativeConstant.evalBall S st.newtonIters st.taylorTerms xs
  set f0 := c.form.phaseConstant.evalBall S st.newtonIters st.taylorTerms xs
  have hstep : (integralStep S st c xs cs (c.startRoute cls).length d (some (FBall.zero, f1, f0)) (0, lt₁)).isSome := by
    rcases h : integralStep S st c xs cs (c.startRoute cls).length d (some (FBall.zero, f1, f0)) (0, lt₁) with _ | r
    · rw [h, integralFold_none] at hout; exact absurd hout (by simp)
    · simp
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hstep
  unfold integralStep at hr
  simp only [Option.bind_some] at hr
  split at hr
  · exact absurd hr (by simp)
  · obtain ⟨⟨g1, g0, Bh⟩, hc, -⟩ := Option.bind_eq_some_iff.1 hr
    exact ⟨g1, g0, Bh, hc⟩

theorem routeSum_nil (f : CurveForm n) (d : ClosedFormDifferential) (pre : ℕ) (x : Fin n → ℝ) (c1 c0 : ℂ) :
    routeSum f d pre [] [] x c1 c0 = 0 := by
  simp [routeSum, routeLifts, integralList]

theorem routeLifts_cons (f : CurveForm n) (x : Fin n → ℝ) (l : LegSpec n) (ls : List (LegSpec n)) (y : ℝ → ℂ)
    (ys : List (ℝ → ℂ)) (c1 c0 : ℂ) :
    routeLifts f x (l :: ls) (y :: ys) c1 c0 =
      (l.at x, liftOf f x (l.at x) y c1 c0) ::
        routeLifts f x ls ys ((liftOf f x (l.at x) y c1 c0).value 1) ((liftOf f x (l.at x) y c1 c0).phase 1) :=
  rfl

/-- The first leg of a route with more legs after it contributes its full integral. -/
theorem routeSum_cons_cons_zero (f : CurveForm n) (d : ClosedFormDifferential) (l l' : LegSpec n)
    (ls : List (LegSpec n)) (y y' : ℝ → ℂ) (ys : List (ℝ → ℂ)) (x : Fin n → ℝ) (c1 c0 : ℂ) :
    routeSum f d 0 (l :: l' :: ls) (y :: y' :: ys) x c1 c0 =
      (∫ t in (l.at x).domain, f.density x d (l.at x) (liftOf f x (l.at x) y c1 c0) t) +
        routeSum f d 0 (l' :: ls) (y' :: ys) x ((liftOf f x (l.at x) y c1 c0).value 1)
          ((liftOf f x (l.at x) y c1 c0).phase 1) := by
  simp only [routeSum, routeLifts_cons, List.drop_zero, integralList]

/-- The only leg of a route: the finite part of its truncated integral. -/
theorem routeSum_single_zero (f : CurveForm n) (d : ClosedFormDifferential) (l : LegSpec n) (y : ℝ → ℂ)
    (x : Fin n → ℝ) (c1 c0 : ℂ) :
    routeSum f d 0 [l] [y] x c1 c0 = legFP f x d (l.at x, liftOf f x (l.at x) y c1 c0) := by
  simp only [routeSum, routeLifts, List.drop_zero, integralList, legFP]
  rfl

theorem routeSum_cons_succ (f : CurveForm n) (d : ClosedFormDifferential) (k : ℕ) (l : LegSpec n)
    (ls : List (LegSpec n)) (y : ℝ → ℂ) (ys : List (ℝ → ℂ)) (x : Fin n → ℝ) (c1 c0 : ℂ) :
    routeSum f d (k + 1) (l :: ls) (y :: ys) x c1 c0 =
      routeSum f d k ls ys x ((liftOf f x (l.at x) y c1 c0).value 1)
        ((liftOf f x (l.at x) y c1 c0).phase 1) := by
  simp only [routeSum, routeLifts_cons, List.drop_succ_cons]

theorem density_congr (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential) (l : Leg)
    {s₁ s₂ : SheetLift} {t : ℝ} (hv : s₁.value t = s₂.value t) (hp : s₁.phase t = s₂.phase t) :
    f.density x d l s₁ t = f.density x d l s₂ t := by
  cases d <;> simp [CurveForm.density, hv, hp]

/-- The facts at a chord end of the last leg `lt` (lift `s`) that the route check certifies for the differential `d`:
literally the hypotheses of `chart_end_differentiableWithinAt` which are computed checks (`route_tail_chord`). -/
def ChordEndFacts (S : ℕ) (st : Settings) (f : CurveForm n) (b : CertifiedParameters n)
    (d : ClosedFormDifferential) (lt : LegTrack n) (ch : EndChart n) (tail : TubePiece) (zr tauS : FBall)
    (cert : PrincipalCert n) (s : (Fin n → ℝ) → SheetLift) : Prop :=
  TailData S ch lt.spec (b.toBalls S) tail zr tauS ∧
  ch.valid S st f (b.toBalls S) cert tail zr tauS = true ∧
  (tail.t₀ : ℝ) < tail.t₁ ∧ (tail.t₁ : ℝ) < 1 ∧
  krawczykDisc S f.poly (b.toBalls S) (lt.spec.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true ∧
  (∀ x, b.Mem x → f.LiftAdmissible x (lt.spec.at x) (s x)) ∧
  (∀ x, b.Mem x → ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S ((s x).y t)) ∧
  ∃ f1 f0 B0, tailBall? S st f (b.toBalls S) lt.spec ch tail zr tauS cert d f1 f0 = some B0 ∧
    ∀ x, b.Mem x → ∃ (yg : ℝ → ℂ) (c1 c0 : ℂ), TailCtx S f x lt.spec tail yg ∧
      s x = liftOf f x (lt.spec.at x) yg c1 c0 ∧ f1.Contains S ((s x).value tail.t₁) ∧
      f0.Contains S ((s x).phase tail.t₁)

/-- The same at an end at infinity (`route_tail_ray`, the hypotheses of `ray_end_differentiableWithinAt`). -/
def RayEndFacts (S : ℕ) (st : Settings) (f : CurveForm n) (b : CertifiedParameters n)
    (d : ClosedFormDifferential) (lt : LegTrack n) (ch : EndChart n) (tail : TubePiece) (zr tauS : FBall)
    (cert : PrincipalCert n) (s : (Fin n → ℝ) → SheetLift) : Prop :=
  ∃ tailI, rayHand S (b.toBalls S) ch.κ tail = some tailI ∧
    TailData S ch (LegSpec.rayChord (1 / tail.t₀)) (b.toBalls S) tailI zr tauS ∧
    ch.valid S st (f.rayInverted lt.spec.start lt.spec.finish ch.κ) (b.toBalls S) cert tailI zr tauS = true ∧
    krawczykDisc S (f.rayInverted lt.spec.start lt.spec.finish ch.κ).poly (b.toBalls S)
      ((LegSpec.rayChord (n := n) (1 / tail.t₀)).pieceBall S (b.toBalls S) tailI.t₀ tailI.t₁) tailI.disc = true ∧
    (∀ x, b.Mem x → f.LiftAdmissible x (lt.spec.at x) (s x)) ∧
    ∃ f1 f0 B0, tailBallRay? S st f (b.toBalls S) lt.spec ch tail zr tauS cert d f1 f0 = some B0 ∧
      ∀ x, b.Mem x → ∃ (yg : ℝ → ℂ) (c1 c0 : ℂ), RayCtx S f x lt.spec tail yg ∧
        s x = liftOf f x (lt.spec.at x) yg c1 c0 ∧ f1.Contains S ((s x).value tail.t₁) ∧
        f0.Contains S ((s x).phase tail.t₁)

/-- Everything the differentiability of the LAST leg of a route reads from the computed checks, for the family of
lifts `s` of that leg: `LegLiftOk` at every `x` of the box, `PhaseGood` (for `d = dF / F`), and, when the leg
carries a chart or ray tail, the tail facts (`ChordEndFacts` / `RayEndFacts`). It depends on `s` only through its
values on the box. -/
def LastLegFacts (S : ℕ) (st : Settings) (f : CurveForm n) (b : CertifiedParameters n)
    (d : ClosedFormDifferential) (lt : LegTrack n) (s : (Fin n → ℝ) → SheetLift) : Prop :=
  (∀ x, b.Mem x → LegLiftOk S f x lt (lt.spec.at x, s x)) ∧
  (d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ x, b.Mem x → PhaseGood (lt.spec.at x, s x)) ∧
  ∀ ch tail zr tauS cert, lt.tail = some (ch, tail, zr, tauS, cert) →
    (lt.spec.shape ≠ LegShape.ray → ChordEndFacts S st f b d lt ch tail zr tauS cert s) ∧
    (lt.spec.shape = LegShape.ray → RayEndFacts S st f b d lt ch tail zr tauS cert s)

/-- ONE TRACKED LEG WITH START CONSTANTS DIFFERENTIABLE ONLY WITHIN THE BOX: the root, `F'` and `F` at every
`s ∈ [0, endT]`, and the tube integral on `[0, endT]` of every differential, are differentiable within the box.
The tube is `leg_tube_smooth` with zero constants; the constants enter affinely (`legLift_value_affine`,
`legLift_phase_affine`), the integrals by `tube_integral_linear_differentiableWithinAt` and
`tube_integral_log_differentiableWithinAt`. -/
theorem tubeLeg_within {S : ℕ} (hS : 0 < S) {f : CurveForm n} {b : CertifiedParameters n} {lt : LegTrack n}
    {y : (Fin n → ℝ) → ℝ → ℂ} (hl : TubeLeg S f b lt y) (d : ClosedFormDifferential) {K1 K0 : (Fin n → ℝ) → ℂ}
    (hK1 : ∀ x ∈ pbox b, DifferentiableWithinAt ℝ K1 (pbox b) x)
    (hK0 : ∀ x ∈ pbox b, DifferentiableWithinAt ℝ K0 (pbox b) x)
    (hF : d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ x ∈ pbox b,
      ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ), (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)).phase t ≠ 0) :
    (∀ s ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ), ∀ x ∈ pbox b,
      DifferentiableWithinAt ℝ (fun x' => (liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')).y s) (pbox b) x ∧
      DifferentiableWithinAt ℝ (fun x' => (liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')).value s)
        (pbox b) x ∧
      DifferentiableWithinAt ℝ (fun x' => (liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')).phase s)
        (pbox b) x) ∧
    (∀ x ∈ pbox b, DifferentiableWithinAt ℝ (fun x' => ∫ t in (0 : ℝ)..(lt.endT : ℝ),
      f.density x' d (lt.spec.at x') (liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')) t) (pbox b) x) := by
  obtain ⟨U, Y, hUo, hbU, -, hYe, -, hXY, hXv, hXp⟩ :=
    leg_tube_smooth hS hl isOpen_univ (Set.subset_univ _) (K1 := 0) (K0 := 0) contDiffOn_const contDiffOn_const
  have hnn : (0 : ℝ) ≤ (lt.endT : ℝ) := by exact_mod_cast hl.nn
  have hag : ∀ x ∈ pbox b, ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ),
      (legLift f lt.spec Y K1 K0 x).y t = y x t ∧
      (legLift f lt.spec Y K1 K0 x).value t = (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)).value t ∧
      (legLift f lt.spec Y K1 K0 x).phase t = (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)).phase t :=
    fun x hx => legLift_eq_liftOf hYe hx
  have hvel1 : XSmooth 0 (lt.endT : ℝ) U (fun _ x => (lt.spec.at x).velocity) :=
    XSmooth.of_x (contDiff_leg_velocity lt.spec)
  have hint : ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ),
      IntervalIntegrable (fun u => (legLift f lt.spec Y 0 0 x).value u * (lt.spec.at x).velocity)
        MeasureTheory.volume 0 t :=
    fun x hx t ht => (((hXv.mul hvel1).integrableOn_slice hx).mono_set (by
      rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
  have hvelD : ∀ x, DifferentiableWithinAt ℝ (fun x' => (lt.spec.at x').velocity) (pbox b) x := fun x =>
    ((contDiff_leg_velocity lt.spec).differentiable one_ne_zero x).differentiableWithinAt
  -- the tube integral as the `Icc` integral of the `legLift` density
  have hIeq : ∀ x ∈ pbox b, ∫ t in (0 : ℝ)..(lt.endT : ℝ),
      f.density x d (lt.spec.at x) (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)) t =
      ∫ t in Set.Icc 0 (lt.endT : ℝ), f.density x d (lt.spec.at x) (legLift f lt.spec Y K1 K0 x) t := by
    intro x hx
    rw [intervalIntegral.integral_of_le hnn, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun t ht =>
      density_congr f x d _ (hag x hx t ht).2.1.symm (hag x hx t ht).2.2.symm)
  refine ⟨fun s hs x hx => ⟨?_, ?_, ?_⟩, fun x hx => ?_⟩
  · have h : DifferentiableWithinAt ℝ (fun x' => Y s x') (pbox b) x :=
      (hXY.diff s hs x (hbU hx)).differentiableWithinAt
    exact h.congr (fun x' hx' => (hYe x' hx' s hs).symm) (hYe x hx s hs).symm
  · have h := (hK1 x hx).add (hXv.diff s hs x (hbU hx)).differentiableWithinAt
    refine h.congr (fun x' hx' => ?_) ?_
    · simp only [Pi.add_apply]
      rw [← (hag x' hx' s hs).2.1, legLift_value_affine]
    · simp only [Pi.add_apply]
      rw [← (hag x hx s hs).2.1, legLift_value_affine]
  · have h := ((hK0 x hx).add ((hK1 x hx).mul ((differentiableWithinAt_const ((s : ℝ) : ℂ)).mul (hvelD x)))).add
      (hXp.diff s hs x (hbU hx)).differentiableWithinAt
    refine h.congr (fun x' hx' => ?_) ?_
    · simp only [Pi.add_apply, Pi.mul_apply]
      rw [← (hag x' hx' s hs).2.2, legLift_phase_affine f lt.spec Y K1 K0 x' s (hint x' (hbU hx') s hs)]
    · simp only [Pi.add_apply, Pi.mul_apply]
      rw [← (hag x hx s hs).2.2, legLift_phase_affine f lt.spec Y K1 K0 x s (hint x (hbU hx) s hs)]
  · have hK1c : ContinuousOn K1 (pbox b) := fun x hx => (hK1 x hx).continuousWithinAt
    have hK0c : ContinuousOn K0 (pbox b) := fun x hx => (hK0 x hx).continuousWithinAt
    by_cases hd : d = ClosedFormDifferential.logarithmicPhaseDerivative
    · subst hd
      have hpd : ∀ x' ∈ pbox b, ∀ t ∈ Set.Ioo (0 : ℝ) (lt.endT : ℝ),
          HasDerivAt (fun t => (legLift f lt.spec Y 0 0 x').phase t)
            ((legLift f lt.spec Y 0 0 x').value t * (lt.spec.at x').velocity) t := by
        intro x' hx' t ht
        have hc : ContinuousOn (fun u => (legLift f lt.spec Y 0 0 x').value u * (lt.spec.at x').velocity)
            (Set.Icc 0 (lt.endT : ℝ)) := (hXv.mul hvel1).continuousOn_t (hbU hx')
        have hcI := hc.mono Set.Ioo_subset_Icc_self
        have hI : IntervalIntegrable (fun u => (legLift f lt.spec Y 0 0 x').value u * (lt.spec.at x').velocity)
            MeasureTheory.volume 0 t :=
          (hc.mono (by rw [Set.uIcc_of_le ht.1.le]; exact Set.Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable
        have h := (intervalIntegral.integral_hasDerivAt_right hI ((hcI.stronglyMeasurableAtFilter isOpen_Ioo) t ht)
          (hcI.continuousAt (Ioo_mem_nhds ht.1 ht.2))).const_add ((0 : (Fin n → ℝ) → ℂ) x')
        have e : (fun t => (legLift f lt.spec Y 0 0 x').phase t) = fun t => (0 : (Fin n → ℝ) → ℂ) x' +
            ∫ u in (0 : ℝ)..t, (legLift f lt.spec Y 0 0 x').value u * (lt.spec.at x').velocity :=
          funext fun t => legLift_phase_eq f lt.spec Y 0 0 x' t
        rw [e]
        exact h
      have hform : ∀ x' ∈ pbox b, ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ),
          (liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')).phase t =
            K0 x' + K1 x' * (((t - 0 : ℝ) : ℂ) * (lt.spec.at x').velocity) + (legLift f lt.spec Y 0 0 x').phase t := by
        intro x' hx' t ht
        rw [← (hag x' hx' t ht).2.2, legLift_phase_affine f lt.spec Y K1 K0 x' t (hint x' (hbU hx') t ht), sub_zero]
      have hne : ∀ x' ∈ pbox b, ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ),
          K0 x' + K1 x' * (((t - 0 : ℝ) : ℂ) * (lt.spec.at x').velocity) + (legLift f lt.spec Y 0 0 x').phase t ≠ 0 :=
        fun x' hx' t ht => by rw [← hform x' hx' t ht]; exact hF rfl x' hx' t ht
      have h := tube_integral_log_differentiableWithinAt hnn hXv hXp (contDiff_leg_velocity lt.spec)
        (pbox_isCompact b) hbU hK1c hK0c hx (hK1 x hx) (hK0 x hx) hpd hne
      have hEq : ∀ x' ∈ pbox b, ∫ t in (0 : ℝ)..(lt.endT : ℝ), f.density x'
          ClosedFormDifferential.logarithmicPhaseDerivative (lt.spec.at x')
          (liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')) t =
          ∫ t in (0 : ℝ)..(lt.endT : ℝ), (K1 x' + (legLift f lt.spec Y 0 0 x').value t) *
            (lt.spec.at x').velocity / (K0 x' + K1 x' * (((t - 0 : ℝ) : ℂ) * (lt.spec.at x').velocity) +
              (legLift f lt.spec Y 0 0 x').phase t) := by
        intro x' hx'
        refine intervalIntegral.integral_congr (fun t ht => ?_)
        rw [Set.uIcc_of_le hnn] at ht
        show (liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')).value t * (lt.spec.at x').velocity /
          (liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')).phase t = _
        rw [hform x' hx' t ht, ← (hag x' hx' t ht).2.1, legLift_value_affine]
      exact h.congr (fun x' hx' => hEq x' hx') (hEq x hx)
    · have h := tube_integral_linear_differentiableWithinAt f lt.spec d hd hnn hUo hXv hXp hbU
        (s := fun x' => liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x'))
        (fun x' hx' t ht => by rw [← (hag x' hx' t ht).2.1, legLift_value_affine])
        (fun x' hx' t ht => by
          rw [← (hag x' hx' t ht).2.2, legLift_phase_affine f lt.spec Y K1 K0 x' t (hint x' (hbU hx') t ht),
            sub_zero])
        hx (hK1 x hx) (hK0 x hx)
      have hIeq' : ∀ x' ∈ pbox b, ∫ t in (0 : ℝ)..(lt.endT : ℝ),
          f.density x' d (lt.spec.at x') (liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')) t =
          ∫ t in Set.Icc 0 (lt.endT : ℝ),
            f.density x' d (lt.spec.at x') (liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')) t := by
        intro x' _
        rw [intervalIntegral.integral_of_le hnn, MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact h.congr (fun x' hx' => hIeq' x' hx') (hIeq' x hx)


/-- A HEAD LEG (`liftHead`, anchored at `t₀ > 0`) WITH JUNCTION VALUES DIFFERENTIABLE WITHIN THE BOX: on the tube
`[t₀, e]` the lift is in affine form over the zero-constant anchored lift of `lift_x_smooth` (start `t₀`), so its
values at every `τ ∈ [t₀, e]` and its tube integral of every differential are differentiable within the box. -/
theorem headLeg_within {S : ℕ} (hS : 0 < S) (f : CurveForm n) (b : CertifiedParameters n) (l : LegSpec n)
    (pieces : List TubePiece) {t₀ e : ℚ} (ht₀ : (0 : ℝ) < t₀) (hte : t₀ ≤ e)
    (hK : ∀ pc ∈ pieces, krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) pc.t₀ pc.t₁) pc.disc = true)
    (hR : piecesDenOk S f.secondDerivative (b.toBalls S) l pieces = true)
    {y : (Fin n → ℝ) → ℝ → ℂ} (hy : ∀ x ∈ pbox b, TrackRes S f.poly x l pieces t₀ e (y x))
    {V A0 B0 : (Fin n → ℝ) → ℂ}
    (hint : ∀ x ∈ pbox b, ContinuousOn
      (fun u => (liftHead f x (l.at x) (y x) t₀ (V x) (A0 x) (B0 x)).value u) (Set.Icc 0 (e : ℝ)))
    (hV : ∀ x ∈ pbox b, DifferentiableWithinAt ℝ
      (fun x' => (liftHead f x' (l.at x') (y x') t₀ (V x') (A0 x') (B0 x')).value t₀) (pbox b) x)
    (hP : ∀ x ∈ pbox b, DifferentiableWithinAt ℝ
      (fun x' => (liftHead f x' (l.at x') (y x') t₀ (V x') (A0 x') (B0 x')).phase t₀) (pbox b) x)
    (d : ClosedFormDifferential)
    (hF : d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ x ∈ pbox b, ∀ t ∈ Set.Icc (t₀ : ℝ) e,
      (liftHead f x (l.at x) (y x) t₀ (V x) (A0 x) (B0 x)).phase t ≠ 0) :
    (∀ τ ∈ Set.Icc (t₀ : ℝ) e, ∀ x ∈ pbox b,
      DifferentiableWithinAt ℝ (fun x' => y x' τ) (pbox b) x ∧
      DifferentiableWithinAt ℝ (fun x' => (liftHead f x' (l.at x') (y x') t₀ (V x') (A0 x') (B0 x')).value τ)
        (pbox b) x ∧
      DifferentiableWithinAt ℝ (fun x' => (liftHead f x' (l.at x') (y x') t₀ (V x') (A0 x') (B0 x')).phase τ)
        (pbox b) x) ∧
    (∀ x ∈ pbox b, DifferentiableWithinAt ℝ (fun x' => ∫ t in (t₀ : ℝ)..e,
      f.density x' d (l.at x') (liftHead f x' (l.at x') (y x') t₀ (V x') (A0 x') (B0 x')) t) (pbox b) x) := by
  have hte' : (t₀ : ℝ) ≤ e := by exact_mod_cast hte
  obtain ⟨U, Y, hUo, hbU, -, hYe, -, hXY, hXv, hXp⟩ := lift_x_smooth hS hte hK hR (B := pbox b)
    (fun x hx => CertifiedParameters.toBalls_contains hS hx) (pbox_isCompact b) hy isOpen_univ
    (Set.subset_univ _) (K1 := 0) (K0 := 0) contDiffOn_const contDiffOn_const
  set s : (Fin n → ℝ) → SheetLift := fun x => liftHead f x (l.at x) (y x) t₀ (V x) (A0 x) (B0 x) with hs
  have hvel1 : XSmooth (t₀ : ℝ) e U (fun _ x => (l.at x).velocity) := XSmooth.of_x (contDiff_leg_velocity l)
  -- F' on the tube
  have hsv : ∀ x ∈ pbox b, ∀ t ∈ Set.Icc (t₀ : ℝ) e,
      (s x).value t = (s x).value t₀ + liftFp f.secondDerivative l Y 0 t₀ t x := by
    intro x hx t ht
    have e1 : (s x).value t = V x + ∫ u in (t₀ : ℝ)..t, legG f x (l.at x) (y x) u := by
      show headV f x (l.at x) (y x) t₀ (V x) (A0 x) t = _
      rw [headV, if_pos (lt_of_lt_of_le ht₀ ht.1)]
    have e2 : (s x).value t₀ = V x := by
      show headV f x (l.at x) (y x) t₀ (V x) (A0 x) t₀ = _
      rw [headV, if_pos ht₀, intervalIntegral.integral_same, add_zero]
    have e3 : liftFp f.secondDerivative l Y 0 t₀ t x = ∫ u in (t₀ : ℝ)..t, legG f x (l.at x) (y x) u := by
      simp only [liftFp, Pi.zero_apply, zero_add]
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [Set.uIcc_of_le ht.1] at hu
      simp only [legG]
      rw [hYe x hx u ⟨hu.1, hu.2.trans ht.2⟩]
    rw [e1, e2, e3]
  have hint0 : ∀ x ∈ U, ∀ t ∈ Set.Icc (t₀ : ℝ) e, IntervalIntegrable
      (fun u => liftFp f.secondDerivative l Y 0 t₀ u x * (l.at x).velocity) MeasureTheory.volume t₀ t :=
    fun x hx t ht => (((hXv.mul hvel1).integrableOn_slice hx).mono_set (by
      rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
  -- F on the tube
  have hsp : ∀ x ∈ pbox b, ∀ t ∈ Set.Icc (t₀ : ℝ) e,
      (s x).phase t = (s x).phase t₀ + (s x).value t₀ * (((t - t₀ : ℝ) : ℂ) * (l.at x).velocity) +
        liftF f.secondDerivative l Y 0 0 t₀ t x := by
    intro x hx t ht
    have hg : ∀ c : ℝ, 0 ≤ c → c ≤ e → IntervalIntegrable (fun u => (s x).value u * (l.at x).velocity)
        MeasureTheory.volume 0 c := fun c hc0 hce =>
      (((hint x hx).mul continuousOn_const).mono (by
        rw [Set.uIcc_of_le hc0]; exact Set.Icc_subset_Icc le_rfl hce)).intervalIntegrable
    have hph : ∀ c : ℝ, (s x).phase c = B0 x + ∫ u in (0 : ℝ)..c, (s x).value u * (l.at x).velocity :=
      fun c => rfl
    have hsplit : (s x).phase t = (s x).phase t₀ + ∫ u in (t₀ : ℝ)..t, (s x).value u * (l.at x).velocity := by
      rw [hph t, hph t₀, add_assoc, intervalIntegral.integral_add_adjacent_intervals
        (hg t₀ ht₀.le hte') (by
          have := hg t (ht₀.le.trans ht.1) ht.2
          exact (this.symm.trans (hg t₀ ht₀.le hte')).symm)]
    have hmid : ∫ u in (t₀ : ℝ)..t, (s x).value u * (l.at x).velocity =
        ∫ u in (t₀ : ℝ)..t, ((s x).value t₀ * (l.at x).velocity +
          liftFp f.secondDerivative l Y 0 t₀ u x * (l.at x).velocity) := by
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [Set.uIcc_of_le ht.1] at hu
      rw [hsv x hx u ⟨hu.1, hu.2.trans ht.2⟩]
      ring
    rw [hsplit, hmid, intervalIntegral.integral_add intervalIntegrable_const (hint0 x (hbU hx) t ht),
      intervalIntegral.integral_const]
    simp only [liftF, Pi.zero_apply, zero_add, Complex.real_smul]
    ring
  have hK1 : ∀ x ∈ pbox b, DifferentiableWithinAt ℝ (fun x' => (s x').value t₀) (pbox b) x := hV
  have hK0 : ∀ x ∈ pbox b, DifferentiableWithinAt ℝ (fun x' => (s x').phase t₀) (pbox b) x := hP
  have hvelD : ∀ x, DifferentiableWithinAt ℝ (fun x' => (l.at x').velocity) (pbox b) x := fun x =>
    ((contDiff_leg_velocity l).differentiable one_ne_zero x).differentiableWithinAt
  refine ⟨fun τ hτ x hx => ⟨?_, ?_, ?_⟩, fun x hx => ?_⟩
  · have h : DifferentiableWithinAt ℝ (fun x' => Y τ x') (pbox b) x :=
      (hXY.diff τ hτ x (hbU hx)).differentiableWithinAt
    exact h.congr (fun x' hx' => (hYe x' hx' τ hτ).symm) (hYe x hx τ hτ).symm
  · have h := (hK1 x hx).add (hXv.diff τ hτ x (hbU hx)).differentiableWithinAt
    exact h.congr (fun x' hx' => hsv x' hx' τ hτ) (hsv x hx τ hτ)
  · have h := ((hK0 x hx).add ((hK1 x hx).mul ((differentiableWithinAt_const ((τ - t₀ : ℝ) : ℂ)).mul
      (hvelD x)))).add (hXp.diff τ hτ x (hbU hx)).differentiableWithinAt
    refine h.congr (fun x' hx' => ?_) ?_
    · simp only [Pi.add_apply, Pi.mul_apply]; exact hsp x' hx' τ hτ
    · simp only [Pi.add_apply, Pi.mul_apply]; exact hsp x hx τ hτ
  · have hIeq : ∀ x' ∈ pbox b, ∫ t in (t₀ : ℝ)..e, f.density x' d (l.at x') (s x') t =
        ∫ t in Set.Icc (t₀ : ℝ) e, f.density x' d (l.at x') (s x') t := by
      intro x' _
      rw [intervalIntegral.integral_of_le hte', MeasureTheory.integral_Icc_eq_integral_Ioc]
    by_cases hd : d = ClosedFormDifferential.logarithmicPhaseDerivative
    · subst hd
      have hK1c : ContinuousOn (fun x' => (s x').value t₀) (pbox b) := fun x hx => (hK1 x hx).continuousWithinAt
      have hK0c : ContinuousOn (fun x' => (s x').phase t₀) (pbox b) := fun x hx => (hK0 x hx).continuousWithinAt
      have hpd : ∀ x' ∈ pbox b, ∀ t ∈ Set.Ioo (t₀ : ℝ) e, HasDerivAt
          (fun t => liftF f.secondDerivative l Y 0 0 t₀ t x')
          (liftFp f.secondDerivative l Y 0 t₀ t x' * (l.at x').velocity) t := by
        intro x' hx' t ht
        have hc : ContinuousOn (fun u => liftFp f.secondDerivative l Y 0 t₀ u x' * (l.at x').velocity)
            (Set.Icc (t₀ : ℝ) e) := (hXv.mul hvel1).continuousOn_t (hbU hx')
        have hcI := hc.mono Set.Ioo_subset_Icc_self
        have hI := hint0 x' (hbU hx') t (Set.Ioo_subset_Icc_self ht)
        have h := (intervalIntegral.integral_hasDerivAt_right hI ((hcI.stronglyMeasurableAtFilter isOpen_Ioo) t ht)
          (hcI.continuousAt (Ioo_mem_nhds ht.1 ht.2))).const_add ((0 : (Fin n → ℝ) → ℂ) x')
        exact h
      have hne : ∀ x' ∈ pbox b, ∀ t ∈ Set.Icc (t₀ : ℝ) e,
          (s x').phase t₀ + (s x').value t₀ * (((t - t₀ : ℝ) : ℂ) * (l.at x').velocity) +
            liftF f.secondDerivative l Y 0 0 t₀ t x' ≠ 0 := fun x' hx' t ht => by
        rw [← hsp x' hx' t ht]; exact hF rfl x' hx' t ht
      have h := tube_integral_log_differentiableWithinAt hte' hXv hXp (contDiff_leg_velocity l)
        (pbox_isCompact b) hbU hK1c hK0c hx (hK1 x hx) (hK0 x hx) hpd hne
      have hEq : ∀ x' ∈ pbox b, ∫ t in (t₀ : ℝ)..e, f.density x' ClosedFormDifferential.logarithmicPhaseDerivative
          (l.at x') (s x') t = ∫ t in (t₀ : ℝ)..e, ((s x').value t₀ + liftFp f.secondDerivative l Y 0 t₀ t x') *
            (l.at x').velocity / ((s x').phase t₀ + (s x').value t₀ * (((t - t₀ : ℝ) : ℂ) * (l.at x').velocity) +
              liftF f.secondDerivative l Y 0 0 t₀ t x') := by
        intro x' hx'
        refine intervalIntegral.integral_congr (fun t ht => ?_)
        rw [Set.uIcc_of_le hte'] at ht
        show (s x').value t * (l.at x').velocity / (s x').phase t = _
        rw [hsv x' hx' t ht, hsp x' hx' t ht]
      exact h.congr (fun x' hx' => hEq x' hx') (hEq x hx)
    · have h := tube_integral_linear_differentiableWithinAt f l d hd hte' hUo hXv hXp hbU
        (K1 := fun x' => (s x').value t₀) (K0 := fun x' => (s x').phase t₀) (s := s)
        (fun x' hx' t ht => hsv x' hx' t ht) (fun x' hx' t ht => hsp x' hx' t ht) hx (hK1 x hx) (hK0 x hx)
      exact h.congr (fun x' hx' => hIeq x' hx') (hIeq x hx)

/-- THE HEAD LEG OF A ROUTE, ALL ITS PARTS DIFFERENTIABLE WITHIN THE BOX: for the head lift family
`H x = liftHead … (YG x) hd.t₀ (V x) a0 b0` with the checked head data, the junction values (`start_junction_value`,
`start_junction_phase`), the values on `[t₀, endT]` and the tube integral (`headLeg_within`), and, for every
differential whose head ball the check computed, the start finite part (`start_finitePart_differentiableWithinAt`). -/
theorem head_route_parts {S : ℕ} (hS : 0 < S) (c : IntrinsicSolvedCurveData n) (st : Settings)
    (b : CertifiedParameters n) (lt₁ : LegTrack n) {ch : EndChart n} {hd : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (hh : lt₁.head = some (ch, hd, zr, tauS, cert))
    (htd : TailData S ch lt₁.spec.rev (b.toBalls S) hd.rev zr tauS)
    (hvalid : ch.valid S st c.form (b.toBalls S) cert hd.rev zr tauS = true)
    (h0p : (0 : ℝ) < hd.t₀) (h01p : (hd.t₀ : ℝ) < hd.t₁) (h1p : (hd.t₁ : ℝ) ≤ 1)
    (hkrh : krawczykDisc S c.form.poly (b.toBalls S)
      (lt₁.spec.rev.pieceBall S (b.toBalls S) hd.rev.t₀ hd.rev.t₁) hd.rev.disc = true)
    (hsh : lt₁.spec.shape ≠ LegShape.ray) (hte : hd.t₀ ≤ lt₁.endT)
    (hK : ∀ pc ∈ lt₁.pieces, krawczykDisc S c.form.poly (b.toBalls S)
      (lt₁.spec.pieceBall S (b.toBalls S) pc.t₀ pc.t₁) pc.disc = true)
    (hR : piecesDenOk S c.form.secondDerivative (b.toBalls S) lt₁.spec lt₁.pieces = true)
    {YG : (Fin n → ℝ) → ℝ → ℂ} {V : (Fin n → ℝ) → ℂ}
    (hy : ∀ x ∈ pbox b, TrackRes S c.form.poly x lt₁.spec lt₁.pieces hd.t₀ lt₁.endT (YG x))
    (hLL : ∀ x ∈ pbox b, LegLiftOk S c.form x lt₁
      (lt₁.spec.at x, liftHead c.form x (lt₁.spec.at x) (YG x) hd.t₀ (V x) (c.startFprime x) (c.startF x)))
    (hTO : ∀ x ∈ pbox b, TailOk S c.form x (b.toBalls S) lt₁
      (lt₁.spec.at x, liftHead c.form x (lt₁.spec.at x) (YG x) hd.t₀ (V x) (c.startFprime x) (c.startF x)))
    (d : ClosedFormDifferential)
    (hF : d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ x ∈ pbox b, ∀ t ∈ Set.Icc (hd.t₀ : ℝ) lt₁.endT,
      (liftHead c.form x (lt₁.spec.at x) (YG x) hd.t₀ (V x) (c.startFprime x) (c.startF x)).phase t ≠ 0) :
    (∀ τ ∈ Set.Icc (hd.t₀ : ℝ) lt₁.endT, ∀ x ∈ pbox b,
      DifferentiableWithinAt ℝ (fun x' => YG x' τ) (pbox b) x ∧
      DifferentiableWithinAt ℝ (fun x' =>
        (liftHead c.form x' (lt₁.spec.at x') (YG x') hd.t₀ (V x') (c.startFprime x') (c.startF x')).value τ)
        (pbox b) x ∧
      DifferentiableWithinAt ℝ (fun x' =>
        (liftHead c.form x' (lt₁.spec.at x') (YG x') hd.t₀ (V x') (c.startFprime x') (c.startF x')).phase τ)
        (pbox b) x) ∧
    (∀ x ∈ pbox b, DifferentiableWithinAt ℝ (fun x' => ∫ t in (hd.t₀ : ℝ)..lt₁.endT, c.form.density x' d
      (lt₁.spec.at x') (liftHead c.form x' (lt₁.spec.at x') (YG x') hd.t₀ (V x') (c.startFprime x') (c.startF x')) t)
      (pbox b) x) ∧
    (∀ {f1 f0 B : FBall}, headBall? S st c.form (b.toBalls S) lt₁.spec ch hd zr tauS cert d f1 f0 = some B →
      (∀ x, b.Mem x → f1.Contains S
        ((liftHead c.form x (lt₁.spec.at x) (YG x) hd.t₀ (V x) (c.startFprime x) (c.startF x)).value hd.t₀)) →
      (∀ x, b.Mem x → f0.Contains S
        ((liftHead c.form x (lt₁.spec.at x) (YG x) hd.t₀ (V x) (c.startFprime x) (c.startF x)).phase hd.t₀)) →
      ∀ x ∈ pbox b, DifferentiableWithinAt ℝ (fun x' => finitePart fun ε : ℝ => ∫ t in ε..(hd.t₀ : ℝ),
        c.form.density x' d (lt₁.spec.at x')
          (liftHead c.form x' (lt₁.spec.at x') (YG x') hd.t₀ (V x') (c.startFprime x') (c.startF x')) t) (pbox b) x) := by
  let H : (Fin n → ℝ) → SheetLift := fun x =>
    liftHead c.form x (lt₁.spec.at x) (YG x) hd.t₀ (V x) (c.startFprime x) (c.startF x)
  have hte' : (hd.t₀ : ℝ) ≤ lt₁.endT := by exact_mod_cast hte
  have hadm : ∀ x, b.Mem x → c.form.LiftAdmissible x (lt₁.spec.at x) (H x) := fun x hx => (hLL x hx).adm
  have hdisc : ∀ x, b.Mem x → ∀ t ∈ Set.Ioo (hd.t₀ : ℝ) hd.t₁, hd.disc.Contains S ((H x).y t) := fun x hx =>
    ((hTO x hx).2 ch hd zr tauS cert hh).2.2.2.2.2.2
  have hvc : ∀ x, b.Mem x → ContinuousOn (H x).value (Set.Icc 0 (hd.t₀ : ℝ)) := fun x hx =>
    (hLL x hx).contV.mono (Set.Icc_subset_Icc le_rfl hte')
  have hpc : ∀ x, b.Mem x → ContinuousOn (H x).phase (Set.Icc 0 (hd.t₀ : ℝ)) := fun x hx =>
    (hLL x hx).contP.mono (Set.Icc_subset_Icc le_rfl hte')
  obtain ⟨U, Y, hUo, hbU, -, hYe, -, hXY, -, -⟩ := lift_x_smooth hS hte hK hR (B := pbox b)
    (fun x hx => CertifiedParameters.toBalls_contains hS hx) (pbox_isCompact b) hy isOpen_univ
    (Set.subset_univ _) (K1 := 0) (K0 := 0) contDiffOn_const contDiffOn_const
  have hroot : ∀ τ ∈ Set.Icc (hd.t₀ : ℝ) lt₁.endT, ∀ x ∈ pbox b,
      DifferentiableWithinAt ℝ (fun x' => YG x' τ) (pbox b) x := fun τ hτ x hx =>
    ((hXY.diff τ hτ x (hbU hx)).differentiableWithinAt).congr (fun x' hx' => (hYe x' hx' τ hτ).symm)
      (hYe x hx τ hτ).symm
  have hHy : (fun x' => (H x').y hd.t₀) = fun x' => YG x' hd.t₀ := rfl
  have hyt : ∀ x, b.Mem x → ContinuousWithinAt (fun x' => (H x').y hd.t₀) (pbox b) x := fun x hx => by
    rw [hHy]; exact (hroot hd.t₀ ⟨le_rfl, hte'⟩ x hx).continuousWithinAt
  have hV := start_junction_value hS c.form st b htd hvalid h01p h0p h1p hkrh hsh H hadm hdisc hvc
    (fun x hx => (hpc x hx).mono Set.Ioc_subset_Icc_self) hyt (a0 := c.startFprime)
    (fun x _ => liftHead_value_zero _)
    (fun x _ => ((contDiff_startFprime c).differentiable one_ne_zero x).differentiableWithinAt)
  have hP := start_junction_phase hS c.form st b htd hvalid h01p h0p h1p hkrh H hadm hdisc hvc hpc hyt hV
    (b0 := c.startF) (fun x _ => liftHead_phase_zero _)
    (fun x _ => ((contDiff_startF c).differentiable one_ne_zero x).differentiableWithinAt)
  obtain ⟨hvals, hItube⟩ := headLeg_within hS c.form b lt₁.spec lt₁.pieces (t₀ := hd.t₀) (e := lt₁.endT) h0p hte
    hK hR hy (V := V) (A0 := c.startFprime) (B0 := c.startF) (fun x hx => (hLL x hx).contV) hV hP d hF
  refine ⟨hvals, hItube, fun {f1 f0 B} hB hf1 hf0 x hx => ?_⟩
  exact start_finitePart_differentiableWithinAt hS c.form st b htd hvalid h01p h0p h1p hkrh d H hadm hdisc
    (fun x hx => (hvc x hx).mono Set.Ioc_subset_Icc_self) (fun x hx => (hpc x hx).mono Set.Ioc_subset_Icc_self)
    (fun x hx => by rw [hHy]; exact hroot hd.t₀ ⟨le_rfl, hte'⟩ x hx) hV hP hB hf1 hf0 x hx

/-- LAST LEG of the route: the contribution `routeSum f d 0 [lt.spec] [y x'] …` of the last leg is differentiable
within the box. Chartless: `lastFP_eq_full` (finite part = full integral), then the tube integral. Chord tail:
`lastFP_chart` splits the finite part at the chart cut into the tube integral on `[0, endT]` (smooth by
`leg_tube_smooth` / `leg_density_xsmooth` on `[0, endT]`) and the finite part of the tail
(`chart_end_differentiableWithinAt`). Ray tail: `lastFP_ray` and `ray_end_differentiableWithinAt`. -/
theorem lastLeg_differentiableWithinAt {S : ℕ} (hS : 0 < S) (st : Settings) (f : CurveForm n)
    (b : CertifiedParameters n) (d : ClosedFormDifferential) {lt : LegTrack n}
    {y : (Fin n → ℝ) → ℝ → ℂ} (hl : TubeLeg S f b lt y) {K1 K0 : (Fin n → ℝ) → ℂ}
    (hK1 : ∀ x ∈ pbox b, DifferentiableWithinAt ℝ K1 (pbox b) x)
    (hK0 : ∀ x ∈ pbox b, DifferentiableWithinAt ℝ K0 (pbox b) x)
    (hF : d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ x ∈ pbox b,
      ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ), (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)).phase t ≠ 0)
    (hLF : LastLegFacts S st f b d lt (fun x => liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x))) :
    ∀ x ∈ pbox b, DifferentiableWithinAt ℝ
      (fun x' => routeSum f d 0 [lt.spec] [y x'] x' (K1 x') (K0 x')) (pbox b) x := by
  obtain ⟨hpt, hItube⟩ := tubeLeg_within hS hl d hK1 hK0 hF
  have hnn : (0 : ℝ) ≤ (lt.endT : ℝ) := by exact_mod_cast hl.nn
  rcases htl : lt.tail with _ | ⟨ch, tail, zr, tauS, cert⟩
  · -- a chartless last leg
    have hE : (lt.endT : ℝ) = 1 := by rw [LegTrack.endT_none htl]; norm_num
    have hsh : lt.spec.shape ≠ LegShape.ray := hl.shape htl
    have key : ∀ x ∈ pbox b, routeSum f d 0 [lt.spec] [y x] x (K1 x) (K0 x) =
        ∫ t in (0 : ℝ)..(lt.endT : ℝ),
          f.density x d (lt.spec.at x) (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)) t := by
      intro x hx
      have h1 := lastFP_eq_full f x d (hLF.1 x hx) htl
        (fun hd t ht => hF hd x hx t (by rw [hE]; exact ht))
      rw [routeSum_single_zero]
      unfold legFP
      refine h1.trans ?_
      rw [leg_domain_of_ne_ray _ hsh, hE, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Icc_eq_integral_Ioc]
    intro x hx
    exact (hItube x hx).congr (fun x' hx' => key x' hx') (key x hx)
  · -- a chart- or ray-ended last leg
    obtain ⟨hLO, hPG, hT⟩ := hLF
    intro x₀ hx₀
    have hEt : (lt.endT : ℝ) = (tail.t₁ : ℝ) := by rw [LegTrack.endT_some htl]
    have hte0 : (0 : ℝ) < tail.t₁ := by
      have := (hLO x₀ hx₀).endT_pos
      rw [LegTrack.endT_some htl] at this
      exact_mod_cast this
    have hmem : (tail.t₁ : ℝ) ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ) := ⟨hte0.le, by rw [hEt]⟩
    -- the junction data at `t₁` and the tube integral on `[0, t₁]` (`tubeLeg_within`)
    have hyt : ∀ x, b.Mem x → DifferentiableWithinAt ℝ
        (fun x' => (liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')).y tail.t₁) (pbox b) x :=
      fun x hx => (hpt _ hmem x hx).1
    have hut : ∀ x, b.Mem x → DifferentiableWithinAt ℝ
        (fun x' => (liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')).value tail.t₁) (pbox b) x :=
      fun x hx => (hpt _ hmem x hx).2.1
    have hvt : ∀ x, b.Mem x → DifferentiableWithinAt ℝ
        (fun x' => (liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')).phase tail.t₁) (pbox b) x :=
      fun x hx => (hpt _ hmem x hx).2.2
    have hI : DifferentiableWithinAt ℝ (fun x' => ∫ t in (0 : ℝ)..(tail.t₁ : ℝ),
        f.density x' d (lt.spec.at x') (liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')) t) (pbox b) x₀ := by
      have h := hItube x₀ hx₀
      rw [hEt] at h
      exact h
    by_cases hray : lt.spec.shape = LegShape.ray
    · -- an end at infinity
      obtain ⟨tailI, hh, htd, hvalid, htube, hadm, f1, f0, B0, hB, hlift⟩ := (hT ch tail zr tauS cert htl).2 hray
      have hdT := ray_end_differentiableWithinAt hS f st b hray hh htd hvalid htube d
        (fun x' => liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')) hadm hyt hut hvt hB hlift x₀ hx₀
      obtain ⟨tailI', J, hh', hJ, hBJ⟩ := tailBallRay?_eq hB
      obtain rfl : tailI = tailI' := Option.some.inj (hh.symm.trans hh')
      have hfin := ray_end_hfin hS f st b cert hh htd htube d
        (fun x' => liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')) hJ hBJ hlift
      have hpos : 0 < ch.e := tailJetRay?_e_pos hJ
      have key : ∀ x ∈ pbox b, routeSum f d 0 [lt.spec] [y x] x (K1 x) (K0 x) =
          (∫ t in (0 : ℝ)..(tail.t₁ : ℝ), f.density x d (lt.spec.at x)
              (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)) t) +
            finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 / ε), f.density x d (lt.spec.at x)
              (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)) t := by
        intro x hx
        obtain ⟨P, r, L, hFP⟩ := hfin x hx
        obtain ⟨yg, c1, c0, ctx, hs, -, -⟩ := hlift x hx
        have hray' : (lt.spec.at x).shape = LegShape.ray := hray
        have hspan : (lt.spec.at x).span = Set.Ici 0 := Leg.span_of_ray hray'
        obtain ⟨hv, hph⟩ := lift_continuous_span f x (lt.spec.at x) c1 c0
          (by rw [hspan]; exact ctx.hyc) (by rw [hspan]; exact ctx.hden)
        have hint' : (lt.spec.at x).interior = Set.Ioi 0 := by simp only [Leg.interior, hray']
        have hcont : ContinuousOn (fun t => f.density x d (lt.spec.at x)
            (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)) t) (Set.Ici 0) := by
          have hs' : liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x) = liftOf f x (lt.spec.at x) yg c1 c0 := hs
          have e1 : (fun t => f.density x d (lt.spec.at x)
              (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)) t) =
              legIntegrand (lt.spec.at x) d (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)).value
                (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)).phase :=
            funext fun t => CurveForm.density_eq_legIntegrand f x d _ _ t
          rw [e1, hs']
          rw [hspan] at hv hph
          refine legIntegrand_continuousOn _ d hv hph (fun hd t ht => ?_)
          rw [← hs']
          rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with h0 | h0
          · rw [← h0]; exact hF hd x hx 0 ⟨le_rfl, hnn⟩
          · exact (hPG hd x hx).1 t (by show t ∈ (lt.spec.at x).interior; rw [hint']; exact h0)
        have hFPL := lastFP_ray f x d (lt.spec.at x, liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x))
          hte0 hray' hcont hpos hFP
        rw [routeSum_single_zero]
        show legFP f x d (lt.spec.at x, liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)) = _
        rw [hFPL, finitePart_eqE hpos hFP, add_comm]
      exact (hI.add hdT).congr (fun x' hx' => key x' hx') (key x₀ hx₀)
    · -- a chord end
      obtain ⟨htd, hvalid, ht01, ht1, htube, hadm, hdisc, f1, f0, B0, hB, hlift⟩ :=
        (hT ch tail zr tauS cert htl).1 hray
      have hdT := chart_end_differentiableWithinAt hS f st b htd hvalid ht01 ht1 htube d
        (fun x' => liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')) hadm hdisc hyt hut hvt hB hlift x₀ hx₀
      have hfin := chart_end_hfin hS f st b htd htube d
        (fun x' => liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')) hB hlift
      have hpos : 0 < ch.e := tailBall?_e_pos hB
      have key : ∀ x ∈ pbox b, routeSum f d 0 [lt.spec] [y x] x (K1 x) (K0 x) =
          (∫ t in (0 : ℝ)..(tail.t₁ : ℝ), f.density x d (lt.spec.at x)
              (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)) t) +
            finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε), f.density x d (lt.spec.at x)
              (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)) t := by
        intro x hx
        obtain ⟨P, r, L, hFP⟩ := hfin x hx
        obtain ⟨yg, c1, c0, ctx, hs, -, -⟩ := hlift x hx
        have hshape : (lt.spec.at x).shape ≠ LegShape.ray := hray
        have hint' : (lt.spec.at x).interior = Set.Ioo 0 1 := Leg.interior_of_ne_ray hshape
        obtain ⟨-, hv, hph⟩ := lift_continuous f x (lt.spec.at x) c1 c0 ctx.hyc ctx.hden
        have hcont : ContinuousOn (fun t => f.density x d (lt.spec.at x)
            (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)) t) (Set.Ico 0 1) := by
          have hs' : liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x) = liftOf f x (lt.spec.at x) yg c1 c0 := hs
          have e1 : (fun t => f.density x d (lt.spec.at x)
              (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)) t) =
              legIntegrand (lt.spec.at x) d (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)).value
                (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)).phase :=
            funext fun t => CurveForm.density_eq_legIntegrand f x d _ _ t
          rw [e1, hs']
          refine legIntegrand_continuousOn _ d hv hph (fun hd t ht => ?_)
          rw [← hs']
          rcases eq_or_lt_of_le ht.1 with h0 | h0
          · rw [← h0]; exact hF hd x hx 0 ⟨le_rfl, hnn⟩
          · exact (hPG hd x hx).1 t (by show t ∈ (lt.spec.at x).interior; rw [hint']; exact ⟨h0, ht.2⟩)
        have hFPL := lastFP_chart f x d (lt.spec.at x, liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x))
          hte0 ht1 hshape hcont hpos hFP
        rw [routeSum_single_zero]
        show legFP f x d (lt.spec.at x, liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)) = _
        rw [hFPL, finitePart_eqE hpos hFP]
      exact (hI.add hdT).congr (fun x' hx' => key x' hx') (key x₀ hx₀)

/-- INDUCTION over the legs: `routeSum` is differentiable within the box at every point of the box. Each leg
before the last (chartless, `TailsLast`): `tubeLeg_within` (the start constants need only be differentiable within
the box: the lift is affine in them); the next leg's start constants are the end values, again differentiable
within the box. The LAST leg is
`lastLeg_differentiableWithinAt` (chartless, chord tail, ray tail). The facts of the last leg are read from the
computed route check through `hTail`, which depends on the start constants only through their values on the
box, so it passes from a route to the route after its first leg. -/
theorem routeSum_differentiableWithinAt {S : ℕ} (hS : 0 < S) (st : Settings) (f : CurveForm n)
    (b : CertifiedParameters n) (d : ClosedFormDifferential) (pre : ℕ) {tr : List (LegTrack n)}
    {ys : List ((Fin n → ℝ) → ℝ → ℂ)} (hys : List.Forall₂ (TubeLeg S f b) tr ys) (hTL : TailsLast tr)
    {K1 K0 : (Fin n → ℝ) → ℂ}
    (hK1 : ∀ x ∈ pbox b, DifferentiableWithinAt ℝ K1 (pbox b) x)
    (hK0 : ∀ x ∈ pbox b, DifferentiableWithinAt ℝ K0 (pbox b) x)
    (hF : d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ x ∈ pbox b,
      List.Forall₂ (fun lt p => ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ), p.2.phase t ≠ 0) tr
        (routeLifts f x (tr.map LegTrack.spec) (ys.map fun y => y x) (K1 x) (K0 x)))
    (hTail : ∀ lt, tr.getLast? = some lt → ∀ s : (Fin n → ℝ) → SheetLift,
      (∀ x ∈ pbox b, (routeLifts f x (tr.map LegTrack.spec) (ys.map fun y => y x) (K1 x) (K0 x)).getLast? =
        some (lt.spec.at x, s x)) → LastLegFacts S st f b d lt s) :
    ∀ x ∈ pbox b, DifferentiableWithinAt ℝ
      (fun x' => routeSum f d pre (tr.map LegTrack.spec) (ys.map fun y => y x') x' (K1 x') (K0 x'))
      (pbox b) x := by
  induction hys generalizing pre K1 K0 with
  | nil =>
    intro x hx
    have e : ∀ x' : Fin n → ℝ, routeSum f d pre (([] : List (LegTrack n)).map LegTrack.spec)
        ((([] : List ((Fin n → ℝ) → ℝ → ℂ))).map fun y => y x') x' (K1 x') (K0 x') = 0 := fun x' =>
      routeSum_nil f d pre x' _ _
    simp only [e]
    exact differentiableWithinAt_const _
  | @cons lt y tr' ys' hl hrest ih =>
    cases hrest with
    | nil =>
      -- the last leg
      cases pre with
      | succ k =>
        intro x hx
        have e : ∀ x' : Fin n → ℝ, routeSum f d (k + 1) ([lt].map LegTrack.spec)
            ([y].map fun y => y x') x' (K1 x') (K0 x') = 0 := fun x' => by
          simp [routeSum, routeLifts, integralList]
        simp only [e]
        exact differentiableWithinAt_const _
      | zero =>
        intro x hx
        have hF1 : d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ x ∈ pbox b,
            ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ),
              (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)).phase t ≠ 0 := by
          intro hd x' hx' t ht
          have := hF hd x' hx'
          simp only [List.map_cons, List.map_nil, routeLifts, List.forall₂_cons, List.forall₂_nil_right_iff]
            at this
          exact this.1 t ht
        have hLF : LastLegFacts S st f b d lt (fun x => liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)) :=
          hTail lt rfl _ (fun x' hx' => by simp [routeLifts])
        have := lastLeg_differentiableWithinAt hS st f b d hl hK1 hK0 hF1 hLF x hx
        simpa using this
    | @cons lt' y' tr'' ys'' hl' hrest' =>
      -- a leg followed by more legs: chartless
      have hnone : lt.tail = none := hTL.1
      have hE : (lt.endT : ℝ) = 1 := by rw [LegTrack.endT_none hnone]; norm_num
      have hTL' : TailsLast (lt' :: tr'') := hTL.2
      have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ) := ⟨zero_le_one, hE.ge⟩
      have hFleg : d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ x ∈ pbox b,
          ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ), (liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)).phase t ≠ 0 := by
        intro hd x hx t ht
        have := hF hd x hx
        simp only [List.map_cons] at this
        rw [routeLifts_cons, List.forall₂_cons] at this
        exact this.1 t ht
      obtain ⟨hpt, hItube⟩ := tubeLeg_within hS hl d hK1 hK0 hFleg
      have hK1' : ∀ x ∈ pbox b, DifferentiableWithinAt ℝ
          (fun x' => (liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')).value 1) (pbox b) x :=
        fun x hx => (hpt 1 h1mem x hx).2.1
      have hK0' : ∀ x ∈ pbox b, DifferentiableWithinAt ℝ
          (fun x' => (liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')).phase 1) (pbox b) x :=
        fun x hx => (hpt 1 h1mem x hx).2.2
      have hF' : d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ x ∈ pbox b,
          List.Forall₂ (fun lt p => ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ), p.2.phase t ≠ 0) (lt' :: tr'')
            (routeLifts f x ((lt' :: tr'').map LegTrack.spec) ((y' :: ys'').map fun y => y x)
              ((liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)).value 1)
              ((liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)).phase 1)) := by
        intro hd x hx
        have := hF hd x hx
        simp only [List.map_cons] at this
        rw [routeLifts_cons, List.forall₂_cons] at this
        exact this.2
      have hTail' : ∀ lt₂, (lt' :: tr'').getLast? = some lt₂ → ∀ s : (Fin n → ℝ) → SheetLift,
          (∀ x ∈ pbox b, (routeLifts f x ((lt' :: tr'').map LegTrack.spec) ((y' :: ys'').map fun y => y x)
            ((liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)).value 1)
            ((liftOf f x (lt.spec.at x) (y x) (K1 x) (K0 x)).phase 1)).getLast? =
              some (lt₂.spec.at x, s x)) → LastLegFacts S st f b d lt₂ s := by
        intro lt₂ hlast s hs
        refine hTail lt₂ ?_ s (fun x hx => ?_)
        · rw [List.getLast?_cons_cons]; exact hlast
        · have h1 := hs x hx
          simp only [List.map_cons] at h1 ⊢
          rw [routeLifts_cons, List.getLast?_cons, h1]
          rfl
      cases pre with
      | succ k =>
        intro x hx
        have h := ih k hTL' hK1' hK0' hF' hTail' x hx
        refine h.congr (fun x' _ => ?_) ?_
        · simp only [List.map_cons, routeSum_cons_succ]
        · simp only [List.map_cons, routeSum_cons_succ]
      | zero =>
        have hsh : lt.spec.shape ≠ LegShape.ray := hl.shape hnone
        have key : ∀ x' ∈ pbox b, routeSum f d 0 ((lt :: lt' :: tr'').map LegTrack.spec)
            ((y :: y' :: ys'').map fun y => y x') x' (K1 x') (K0 x') =
            (∫ t in (0 : ℝ)..(lt.endT : ℝ),
              f.density x' d (lt.spec.at x') (liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')) t) +
            routeSum f d 0 ((lt' :: tr'').map LegTrack.spec) ((y' :: ys'').map fun y => y x') x'
              ((liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')).value 1)
              ((liftOf f x' (lt.spec.at x') (y x') (K1 x') (K0 x')).phase 1) := by
          intro x' _
          simp only [List.map_cons, routeSum_cons_cons_zero]
          rw [leg_domain_of_ne_ray _ hsh, hE, intervalIntegral.integral_of_le zero_le_one,
            MeasureTheory.integral_Icc_eq_integral_Ioc]
        intro x hx
        have hR := ih 0 hTL' hK1' hK0' hF' hTail' x hx
        exact ((hItube x hx).add hR).congr (fun x' hx' => key x' hx') (key x hx)

/-- The finite part of `∫_ε^{t₀}` of an integrable function is `∫_0^{t₀}`. -/
theorem finitePart_start_of_integrable {g : ℝ → ℂ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hg : IntervalIntegrable g MeasureTheory.volume 0 t₀) :
    finitePart (fun ε : ℝ => ∫ t in ε..t₀, g t) = ∫ t in (0 : ℝ)..t₀, g t := by
  apply finitePart_of_tendsto
  have hint : MeasureTheory.IntegrableOn g (Set.uIcc (0 : ℝ) t₀) := by
    rw [Set.uIcc_of_le ht₀.le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.le).1 hg
  have hc := intervalIntegral.continuousOn_primitive_interval hint
  rw [Set.uIcc_of_le ht₀.le] at hc
  have hcw : ContinuousWithinAt (fun x => ∫ t in (0 : ℝ)..x, g t) (Set.Icc 0 t₀) 0 := hc 0 ⟨le_rfl, ht₀.le⟩
  have hlim : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Icc 0 t₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT ht₀] with ε hε
    exact ⟨hε.1.le, hε.2.le⟩
  have h0 : (∫ t in (0 : ℝ)..0, g t) = 0 := intervalIntegral.integral_same
  have hT := (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..t₀, g t)).sub (hcw.tendsto.comp hlim)
  rw [h0, sub_zero] at hT
  refine hT.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht₀] with ε hε
  have hε' : IntervalIntegrable g MeasureTheory.volume 0 ε :=
    hg.mono_set (by rw [Set.uIcc_of_le hε.1.le, Set.uIcc_of_le ht₀.le]; exact Set.Icc_subset_Icc le_rfl hε.2.le)
  simp only [Function.comp]
  rw [intervalIntegral.integral_interval_sub_left hg hε']

/-- `∫_0^{te} g` is the finite part at `0` of `∫_ε^{t₀} g` plus `∫_{t₀}^{te} g`, for `g` continuous on `[0, te]`. -/
theorem start_split {g : ℝ → ℂ} {t₀ te : ℝ} (h0 : 0 < t₀) (hle : t₀ ≤ te)
    (hg : ContinuousOn g (Set.Icc 0 te)) :
    (∫ t in (0 : ℝ)..te, g t) = (finitePart fun ε : ℝ => ∫ t in ε..t₀, g t) + ∫ t in t₀..te, g t := by
  have h1 : IntervalIntegrable g MeasureTheory.volume 0 t₀ :=
    (hg.mono (by rw [Set.uIcc_of_le h0.le]; exact Set.Icc_subset_Icc le_rfl hle)).intervalIntegrable
  have h2 : IntervalIntegrable g MeasureTheory.volume t₀ te :=
    (hg.mono (by rw [Set.uIcc_of_le hle]; exact Set.Icc_subset_Icc h0.le le_rfl)).intervalIntegrable
  rw [finitePart_start_of_integrable h0 h1, intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- The head ball of the computed head constants. -/
theorem headConsts?_headBall {S : ℕ} {st : Settings} {f : CurveForm n} {xs : Fin n → FBall} {lt : LegTrack n}
    {ch : EndChart n} {hd : TubePiece} {zr tauS : FBall} {cert : PrincipalCert n}
    (hh : lt.head = some (ch, hd, zr, tauS, cert)) {d : ClosedFormDifferential} {f1 f0 g1 g0 Bh : FBall}
    (h : headConsts? S st f xs lt d f1 f0 = some (g1, g0, Bh)) :
    headBall? S st f xs lt.spec ch hd zr tauS cert d g1 g0 = some Bh := by
  unfold headConsts? at h
  rw [hh] at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨B, hB, hres⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at hres
  obtain ⟨rfl, rfl, rfl⟩ := hres
  exact hB

set_option maxHeartbeats 1000000 in
/-- (d') THE ASSEMBLY FOR A ROUTE WHOSE FIRST LEG STARTS AT AN INTEGRABLE BRANCH POINT (a head). The first leg's
lift is `liftHead` (`route_head_families`); its parts on the box are `head_route_parts`: the start piece
`FP ∫_ε^{t₀}` (head ball from the passed fold, `route_head_balls`, `headConsts?_sound`), the tube integral on
`[t₀, endT]`, and the root, `F'`, `F` at every `τ ∈ [t₀, endT]`. `∫_0^{endT} = FP ∫_ε^{t₀} + ∫_{t₀}^{endT}`
(`start_split`). The legs after the head are head-free and start from the head's end values at `1`
(`routeSum_differentiableWithinAt`); a lone head leg with a chord end adds the tail by
`chart_end_differentiableWithinAt_win` (a head leg is no ray). -/
theorem realisation_integral_head {c : IntrinsicSolvedCurveData n}
    (b : CertifiedParameters n) (st : Settings) (cls : PeriodClass) (d : ClosedFormDifferential)
    {lt₁ : LegTrack n} {rest : List (LegTrack n)} (htr : c.trackRealisation st b cls = some (lt₁ :: rest))
    {ch : EndChart n} {hd : TubePiece} {zr tauS : FBall} {cert : PrincipalCert n}
    (hh : lt₁.head = some (ch, hd, zr, tauS, cert))
    (hph : phaseCheck c b st cls d = true) {x : Fin n → ℝ} (hx : b.Mem x) :
    DifferentiableWithinAt ℝ
      (fun y => (c.realisation y (LegChoice.ofBox c b) cls).integral c.form y d) {y | b.Mem y} x := by
  have hS := scaleOf_pos st.bits
  obtain ⟨YG, V, ysR, hysR, hfam⟩ := route_head_families htr hh ⟨x, hx⟩
  let H : (Fin n → ℝ) → SheetLift := fun x' =>
    liftHead c.form x' (lt₁.spec.at x') (YG x') hd.t₀ (V x') (c.startFprime x') (c.startF x')
  obtain ⟨hTL, hTF⟩ := trackRealisation_tails rfl htr
  have hlt₁ : lt₁ ∈ lt₁ :: rest := List.mem_cons_self ..
  obtain ⟨hK, hR⟩ := trackRealisation_tubes htr lt₁ hlt₁
  obtain ⟨-, -, -, -, -, -, -, -, hrnh, -⟩ := route_head_per_x htr hx
  obtain ⟨-, ⟨yx, hHFx⟩, -, -⟩ := hfam x hx
  obtain ⟨-, hsh, -, htd, hvalid, h0p, h01p, h1p, hkrh, hq, -⟩ := hHFx ch hd zr tauS cert hh
  have hLL : ∀ x' ∈ pbox b, LegLiftOk (scaleOf st.bits) c.form x' lt₁ (lt₁.spec.at x', H x') :=
    fun x' hx' => (List.forall₂_cons.1 (hfam x' hx').2.2.1.1).1
  have hTO : ∀ x' ∈ pbox b, TailOk (scaleOf st.bits) c.form x' (b.toBalls (scaleOf st.bits)) lt₁
      (lt₁.spec.at x', H x') :=
    fun x' hx' => (List.forall₂_cons.1 (hfam x' hx').2.2.1.2.1).1
  have hst : lt₁.startT = hd.t₀ := LegTrack.startT_some hh
  have hte : hd.t₀ ≤ lt₁.endT := by rw [← hst]; exact (hLL x hx).startT_lt.le
  have hte' : (hd.t₀ : ℝ) ≤ lt₁.endT := by exact_mod_cast hte
  have hy : ∀ x' ∈ pbox b, TrackRes (scaleOf st.bits) c.form.poly x' lt₁.spec lt₁.pieces hd.t₀ lt₁.endT
      (YG x') := by
    intro x' hx'
    obtain ⟨⟨y, hyr, hag⟩, -⟩ := hfam x' hx'
    rw [hst] at hyr hag
    exact TrackRes.congr_icc hyr hag
  have hPhase : d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ x' ∈ pbox b,
      List.Forall₂ (fun lt p => ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ), p.2.phase t ≠ 0) (lt₁ :: rest)
        ((lt₁.spec.at x', H x') :: routeLifts c.form x' (rest.map LegTrack.spec) (ysR.map fun y => y x')
          ((H x').value 1) ((H x').phase 1)) := by
    intro hlg x' hx'
    obtain ⟨-, -, hpk, -⟩ := hfam x' hx'
    exact forall₂_phase_Icc hpk.1 hpk.2.1 (route_phaseGood htr hph hlg hx' hpk)
  have hF1 : d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ x' ∈ pbox b,
      ∀ t ∈ Set.Icc (0 : ℝ) (lt₁.endT : ℝ), (H x').phase t ≠ 0 := fun hlg x' hx' =>
    (List.forall₂_cons.1 (hPhase hlg x' hx')).1
  obtain ⟨hvals, hItube, hFPs⟩ := head_route_parts hS c st b lt₁ hh htd hvalid h0p h01p h1p hkrh hsh hte hK hR
    hy hLL hTO d (fun hlg x' hx' t ht => hF1 hlg x' hx' t ⟨le_trans h0p.le ht.1, ht.2⟩)
  -- the start piece: the head ball of the passed fold
  obtain ⟨g1, g0, Bh, hc⟩ := route_head_balls htr d hph
  have hBh := headConsts?_headBall hh hc
  have hgs : ∀ x', b.Mem x' → g1.Contains (scaleOf st.bits) ((H x').value hd.t₀) ∧
      g0.Contains (scaleOf st.bits) ((H x').phase hd.t₀) := by
    intro x' hx'
    obtain ⟨-, -, hpk, -⟩ := hfam x' hx'
    obtain ⟨hv0, hp0⟩ := hpk.2.2.2 (lt₁.spec.at x', H x') rfl
    obtain ⟨-, -, -, -, -, -, hdisc⟩ := (hTO x' hx').2 ch hd zr tauS cert hh
    obtain ⟨h1, h2, -, -⟩ := headConsts?_sound hS c.form st b hx' lt₁ hh htd h01p h0p h1p hkrh hq
      (hLL x' hx').adm hdisc ((hLL x' hx').contV.mono (Set.Icc_subset_Icc le_rfl hte'))
      ((hLL x' hx').contP.mono (Set.Icc_subset_Icc le_rfl hte')) d hv0 hp0 hc
    exact ⟨h1, h2⟩
  have hFPs' := hFPs hBh (fun x' hx' => (hgs x' hx').1) (fun x' hx' => (hgs x' hx').2)
  -- the head leg on `[0, endT]`
  have hcont : ∀ x' ∈ pbox b, ContinuousOn (fun t => c.form.density x' d (lt₁.spec.at x') (H x') t)
      (Set.Icc 0 (lt₁.endT : ℝ)) := by
    intro x' hx'
    have e1 : (fun t => c.form.density x' d (lt₁.spec.at x') (H x') t) =
        legIntegrand (lt₁.spec.at x') d (H x').value (H x').phase :=
      funext fun t => CurveForm.density_eq_legIntegrand c.form x' d _ _ t
    rw [e1]
    exact legIntegrand_continuousOn _ d (hLL x' hx').contV (hLL x' hx').contP (fun hlg => hF1 hlg x' hx')
  have hsplit : ∀ x' ∈ pbox b,
      (∫ t in (0 : ℝ)..(lt₁.endT : ℝ), c.form.density x' d (lt₁.spec.at x') (H x') t) =
        (finitePart fun ε : ℝ => ∫ t in ε..(hd.t₀ : ℝ), c.form.density x' d (lt₁.spec.at x') (H x') t) +
          ∫ t in (hd.t₀ : ℝ)..lt₁.endT, c.form.density x' d (lt₁.spec.at x') (H x') t :=
    fun x' hx' => start_split h0p hte' (hcont x' hx')
  have hhead : ∀ x' ∈ pbox b, DifferentiableWithinAt ℝ (fun x'' =>
      ∫ t in (0 : ℝ)..(lt₁.endT : ℝ), c.form.density x'' d (lt₁.spec.at x'') (H x'') t) (pbox b) x' :=
    fun x' hx' => ((hFPs' x' hx').add (hItube x' hx')).congr (fun z hz => hsplit z hz) (hsplit x' hx')
  have hint : ∀ x' ∈ pbox b, (c.realisation x' (LegChoice.ofBox c b) cls).integral c.form x' d =
      integralList c.form x' d (((lt₁.spec.at x', H x') :: routeLifts c.form x' (rest.map LegTrack.spec)
        (ysR.map fun y => y x') ((H x').value 1) ((H x').phase 1)).drop (c.startRoute cls).length) :=
    fun x' hx' => (hfam x' hx').2.2.2 d (fun _ => hph)
  -- the legs after the head
  have hrestD : rest ≠ [] → ∀ k, ∀ x' ∈ pbox b, DifferentiableWithinAt ℝ (fun x'' =>
      routeSum c.form d k (rest.map LegTrack.spec) (ysR.map fun y => y x'') x'' ((H x'').value 1)
        ((H x'').phase 1)) (pbox b) x' := by
    intro hne k
    obtain ⟨q, r, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hnt : lt₁.tail = none := hTL.1
    have hE : (lt₁.endT : ℝ) = 1 := by rw [LegTrack.endT_none hnt]; norm_num
    have h1m : (1 : ℝ) ∈ Set.Icc (hd.t₀ : ℝ) lt₁.endT := ⟨by rw [← hE]; exact hte', hE.symm.le⟩
    refine routeSum_differentiableWithinAt hS st c.form b d k hysR hTL.2
      (K1 := fun x'' => (H x'').value 1) (K0 := fun x'' => (H x'').phase 1)
      (fun x' hx' => (hvals 1 h1m x' hx').2.1) (fun x' hx' => (hvals 1 h1m x' hx').2.2)
      (fun hlg x' hx' => (List.forall₂_cons.1 (hPhase hlg x' hx')).2) ?_
    intro lt hlast s hs'
    have hlt : lt ∈ q :: r := List.mem_of_getLast? hlast
    have hlt' : lt ∈ lt₁ :: q :: r := List.mem_cons_of_mem _ hlt
    have hps : ∀ x' ∈ pbox b, ∃ ps, RoutePackage (scaleOf st.bits) st c b (lt₁ :: q :: r) x' ps ∧
        ps.getLast? = some (lt.spec.at x', s x') := by
      intro x' hx'
      refine ⟨_, (hfam x' hx').2.2.1, ?_⟩
      rw [List.getLast?_cons, hs' x' hx']
      rfl
    refine ⟨fun x' hx' => forall₂_getLast (List.forall₂_cons.1 (hfam x' hx').2.2.1.1).2 hlast (hs' x' hx'),
      fun hlg x' hx' => route_phaseGood htr hph hlg hx' (hfam x' hx').2.2.1 _
        (List.mem_cons_of_mem _ (List.mem_of_getLast? (hs' x' hx'))), ?_⟩
    intro ch' tail zr' tauS' cert' htl
    refine ⟨fun hray => ?_, fun hray => ?_⟩
    · exact route_tail_chord htr ⟨x, hx⟩ d hph hlt' (hrnh lt hlt) htl hray s hps
    · exact route_tail_ray htr ⟨x, hx⟩ d hph hlt' (hrnh lt hlt) htl hray s hps
  rcases hpre : (c.startRoute cls).length with _ | k
  · -- the head leg is scored
    by_cases hne : rest = []
    · -- a lone head leg
      subst hne
      obtain rfl : ysR = [] := List.forall₂_nil_left_iff.1 hysR
      have key0 : ∀ x' ∈ pbox b, (c.realisation x' (LegChoice.ofBox c b) cls).integral c.form x' d =
          legFP c.form x' d (lt₁.spec.at x', H x') := by
        intro x' hx'
        rw [hint x' hx', hpre]
        rfl
      rcases htl : lt₁.tail with _ | ⟨ch', tail, zr', tauS', cert'⟩
      · have hE : (lt₁.endT : ℝ) = 1 := by rw [LegTrack.endT_none htl]; norm_num
        have k2 : ∀ x' ∈ pbox b, legFP c.form x' d (lt₁.spec.at x', H x') =
            ∫ t in (0 : ℝ)..(lt₁.endT : ℝ), c.form.density x' d (lt₁.spec.at x') (H x') t := by
          intro x' hx'
          have h1 := lastFP_eq_full c.form x' d (hLL x' hx') htl
            (fun hlg t ht => hF1 hlg x' hx' t (by rw [hE]; exact ht))
          unfold legFP
          refine h1.trans ?_
          rw [leg_domain_of_ne_ray _ hsh, hE, intervalIntegral.integral_of_le zero_le_one,
            MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact (hhead x hx).congr (fun x' hx' => by rw [key0 x' hx', k2 x' hx']) (by rw [key0 x hx, k2 x hx])
      · have hray : lt₁.spec.shape ≠ LegShape.ray := hsh
        obtain ⟨htdT, hvT, h01T, h1T, hkrT⟩ := (hTF lt₁ hlt₁ ch' tail zr' tauS' cert' htl).1 hray
        obtain ⟨g1', g0', B, hB, hxT⟩ := route_tail_core htr ⟨x, hx⟩ d hph hlt₁ htl H
          (fun x' hx' => ⟨_, (hfam x' hx').2.2.1, rfl⟩)
        rw [tailBallAny?_chord hray] at hB
        have hEt : (lt₁.endT : ℝ) = tail.t₁ := by rw [LegTrack.endT_some htl]
        have hmem : (tail.t₁ : ℝ) ∈ Set.Icc (hd.t₀ : ℝ) lt₁.endT := ⟨by rw [← hEt]; exact hte', hEt.symm.le⟩
        have hwin : ∀ x', b.Mem x' → TailWin (scaleOf st.bits) c.form x' lt₁.spec tail (H x') ∧
            g1'.Contains (scaleOf st.bits) ((H x').value tail.t₁) ∧
            g0'.Contains (scaleOf st.bits) ((H x').phase tail.t₁) := by
          intro x' hx'
          obtain ⟨-, hTo, hc1, hc0⟩ := hxT x' hx'
          obtain ⟨-, -, hw, -⟩ := (hTo.1 ch' tail zr' tauS' cert' htl).1 hray
          exact ⟨hw, hc1, hc0⟩
        have hdT := chart_end_differentiableWithinAt_win hS c.form st b htdT hvT h01T h1T hkrT d H
          (fun x' hx' => (hLL x' hx').adm) (fun x' hx' => (hwin x' hx').1.hdisc)
          (fun x' hx' => (hvals _ hmem x' hx').1) (fun x' hx' => (hvals _ hmem x' hx').2.1)
          (fun x' hx' => (hvals _ hmem x' hx').2.2) hB hwin x hx
        have hfin := chart_end_hfin_win hS c.form st b htdT hkrT d H hB hwin
        have hpos : 0 < ch'.e := tailBall?_e_pos hB
        have ht0 : (0 : ℝ) < tail.t₁ := by rw [← hEt]; exact lt_of_lt_of_le h0p hte'
        have k2 : ∀ x' ∈ pbox b, legFP c.form x' d (lt₁.spec.at x', H x') =
            (∫ t in (0 : ℝ)..(lt₁.endT : ℝ), c.form.density x' d (lt₁.spec.at x') (H x') t) +
              finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
                c.form.density x' d (lt₁.spec.at x') (H x') t := by
          intro x' hx'
          obtain ⟨P, r, L, hFP⟩ := hfin x' hx'
          have hcont' : ContinuousOn (fun t => c.form.density x' d (lt₁.spec.at x') (H x') t) (Set.Ico 0 1) := by
            obtain ⟨-, -, -, hv, hphc, -⟩ := ((hTO x' hx').1 ch' tail zr' tauS' cert' htl).1 hray
            have e1 : (fun t => c.form.density x' d (lt₁.spec.at x') (H x') t) =
                legIntegrand (lt₁.spec.at x') d (H x').value (H x').phase :=
              funext fun t => CurveForm.density_eq_legIntegrand c.form x' d _ _ t
            rw [e1]
            refine legIntegrand_continuousOn _ d hv hphc (fun hlg t ht => ?_)
            rcases eq_or_lt_of_le ht.1 with h0 | h0
            · rw [← h0]; exact hF1 hlg x' hx' 0 ⟨le_rfl, by exact_mod_cast (hLL x' hx').endT_pos.le⟩
            · exact (route_phaseGood htr hph hlg hx' (hfam x' hx').2.2.1 _ (List.mem_cons_self ..)).1 t
                (by show t ∈ (lt₁.spec.at x').interior; rw [Leg.interior_of_ne_ray hsh]; exact ⟨h0, ht.2⟩)
          have hFPL := lastFP_chart c.form x' d (lt₁.spec.at x', H x') ht0 h1T hsh hcont' hpos hFP
          rw [hFPL, finitePart_eqE hpos hFP, hEt]
        exact ((hhead x hx).add hdT).congr (fun x' hx' => by rw [key0 x' hx', k2 x' hx']; rfl)
          (by rw [key0 x hx, k2 x hx]; rfl)
    · -- the head leg, then more legs
      have hdom : ∀ x' ∈ pbox b,
          (∫ t in (lt₁.spec.at x').domain, c.form.density x' d (lt₁.spec.at x') (H x') t) =
            ∫ t in (0 : ℝ)..(lt₁.endT : ℝ), c.form.density x' d (lt₁.spec.at x') (H x') t := by
        intro x' hx'
        obtain ⟨q, r, rfl⟩ := List.exists_cons_of_ne_nil hne
        rw [LegTrack.endT_none hTL.1, Rat.cast_one]
        exact integral_domain_eq_interval _ hsh _
      obtain ⟨q, r, rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨yq, yr, rfl⟩ : ∃ yq yr, ysR = yq :: yr := by
        cases hysR with
        | cons _ _ => exact ⟨_, _, rfl⟩
      have key : ∀ x' ∈ pbox b, (c.realisation x' (LegChoice.ofBox c b) cls).integral c.form x' d =
          (∫ t in (lt₁.spec.at x').domain, c.form.density x' d (lt₁.spec.at x') (H x') t) +
            routeSum c.form d 0 ((q :: r).map LegTrack.spec) ((yq :: yr).map fun y => y x') x'
              ((H x').value 1) ((H x').phase 1) := by
        intro x' hx'
        rw [hint x' hx', hpre]
        simp only [List.map_cons, routeSum, List.drop_zero, routeLifts_cons, integralList]
      exact ((hhead x hx).add (hrestD hne 0 x hx)).congr
        (fun x' hx' => by rw [key x' hx', hdom x' hx']; rfl) (by rw [key x hx, hdom x hx]; rfl)
  · -- the head leg is not scored
    have key : ∀ x' ∈ pbox b, (c.realisation x' (LegChoice.ofBox c b) cls).integral c.form x' d =
        routeSum c.form d k (rest.map LegTrack.spec) (ysR.map fun y => y x') x' ((H x').value 1)
          ((H x').phase 1) := by
      intro x' hx'
      rw [hint x' hx', hpre, List.drop_succ_cons]
      rfl
    by_cases hne : rest = []
    · subst hne
      obtain rfl : ysR = [] := List.forall₂_nil_left_iff.1 hysR
      refine (differentiableWithinAt_const (0 : ℂ)).congr (fun x' hx' => ?_) ?_
      · rw [key x' hx']; simp [routeSum, routeLifts, integralList]
      · rw [key x hx]; simp [routeSum, routeLifts, integralList]
    · exact (hrestD hne k x hx).congr (fun x' hx' => key x' hx') (key x hx)

/-- (d) THE ASSEMBLY: the core of `Period/Diff.realisation_integral_differentiableWithinAt`, with the one
hypothesis the statement there lacks, `hlog` (only for `d = dF / F`: the phase does not vanish on the scored
legs of the realisation, from the SIGN theorem `Re F > 0` or a computed check; for the other differentials
nothing is assumed). Proof: `route_tube_families`, `routeSum_differentiableWithinAt` with
`K1 = startFprime`, `K0 = startF` (`contDiff_startFprime`, `contDiff_startF`, `U' = univ`), and
`DifferentiableWithinAt.congr` on the box. The facts about the last leg (a chart or ray tail included) come
from the computed checks: `route_tail_chord` / `route_tail_ray` (TailFold) and `route_phaseGood`. -/
theorem realisation_integral_differentiableWithinAt_core {c : IntrinsicSolvedCurveData n}
    (b : CertifiedParameters n) (st : Settings) (cls : PeriodClass) (d : ClosedFormDifferential)
    (hroute : (c.trackRealisation st b cls).isSome = true)
    (hph : phaseCheck c b st cls d = true) {x : Fin n → ℝ} (hx : b.Mem x) :
    DifferentiableWithinAt ℝ
      (fun y => (c.realisation y (LegChoice.ofBox c b) cls).integral c.form y d) {y | b.Mem y} x := by
  obtain ⟨tr, htr⟩ := Option.isSome_iff_exists.1 hroute
  by_cases hnh : ∀ lt ∈ tr, lt.head = none
  swap
  · -- a head: only the first leg carries one (`trackRealisation_realises`)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hC2, -, -⟩ := c.trackRealisation_realises st b cls htr hx
    obtain ⟨lt₁, rest, rfl⟩ : ∃ lt₁ rest, tr = lt₁ :: rest := by
      rcases tr with _ | ⟨lt₁, rest⟩
      · exact absurd (fun lt hlt => by simp at hlt) hnh
      · exact ⟨_, _, rfl⟩
    rcases hh : lt₁.head with _ | ⟨ch, hd, zr, tauS, cert⟩
    · refine absurd (fun lt hlt => ?_) hnh
      rcases List.mem_cons.1 hlt with rfl | h
      · exact hh
      · exact hC2 lt h
    · exact realisation_integral_head b st cls d htr hh hph hx
  obtain ⟨ys, hys, hpkg, hint⟩ := route_tube_families htr hnh ⟨x, hx⟩
  have hS := scaleOf_pos st.bits
  obtain ⟨hTL, -⟩ := trackRealisation_tails rfl htr
  have hF : d = ClosedFormDifferential.logarithmicPhaseDerivative → ∀ x' ∈ pbox b,
      List.Forall₂ (fun lt p => ∀ t ∈ Set.Icc (0 : ℝ) (lt.endT : ℝ), p.2.phase t ≠ 0) tr
        (routeLifts c.form x' (tr.map LegTrack.spec) (ys.map fun y => y x') (c.startFprime x')
          (c.startF x')) := by
    intro hd x' hx'
    obtain ⟨hF1, hT1, -, -⟩ := hpkg x' hx'
    exact forall₂_phase_Icc hF1 hT1 (route_phaseGood htr hph hd hx' (hpkg x' hx'))
  have hTail : ∀ lt, tr.getLast? = some lt → ∀ s : (Fin n → ℝ) → SheetLift,
      (∀ x' ∈ pbox b, (routeLifts c.form x' (tr.map LegTrack.spec) (ys.map fun y => y x') (c.startFprime x')
        (c.startF x')).getLast? = some (lt.spec.at x', s x')) →
        LastLegFacts (scaleOf st.bits) st c.form b d lt s := by
    intro lt hlast s hs'
    have hlt : lt ∈ tr := List.mem_of_getLast? hlast
    refine ⟨fun x' hx' => forall₂_getLast (hpkg x' hx').1 hlast (hs' x' hx'), ?_, ?_⟩
    · intro hd x' hx'
      exact route_phaseGood htr hph hd hx' (hpkg x' hx') _ (List.mem_of_getLast? (hs' x' hx'))
    · intro ch tail zr tauS cert htl
      refine ⟨fun hray => ?_, fun hr => ?_⟩
      · exact route_tail_chord htr ⟨x, hx⟩ d hph hlt (hnh lt hlt) htl hray s (fun x' hx' => ⟨_, hpkg x' hx', hs' x' hx'⟩)
      · exact route_tail_ray htr ⟨x, hx⟩ d hph hlt (hnh lt hlt) htl hr s (fun x' hx' => ⟨_, hpkg x' hx', hs' x' hx'⟩)
  have hD := routeSum_differentiableWithinAt hS st c.form b d (c.startRoute cls).length hys hTL
    (K1 := fun x' => c.startFprime x') (K0 := fun x' => c.startF x')
    (fun x' _ => ((contDiff_startFprime c).differentiable one_ne_zero x').differentiableWithinAt)
    (fun x' _ => ((contDiff_startF c).differentiable one_ne_zero x').differentiableWithinAt)
    hF hTail x hx
  refine hD.congr (fun x' hx' => ?_) ?_
  · exact hint x' hx' d (fun _ => hph)
  · exact hint x hx d (fun _ => hph)

end Route

end CatalanCore.Uniform.Decay.Machine.ParamDiff

#print axioms CatalanCore.Uniform.Decay.Machine.ParamDiff.chart_end_differentiableWithinAt
#print axioms CatalanCore.Uniform.Decay.Machine.ParamDiff.ray_end_differentiableWithinAt
#print axioms CatalanCore.Uniform.Decay.Machine.ParamDiff.lastLeg_differentiableWithinAt
#print axioms CatalanCore.Uniform.Decay.Machine.ParamDiff.route_per_x
#print axioms CatalanCore.Uniform.Decay.Machine.ParamDiff.routeSum_differentiableWithinAt
#print axioms CatalanCore.Uniform.Decay.Machine.ParamDiff.realisation_integral_differentiableWithinAt_core
