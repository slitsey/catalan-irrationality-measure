module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Defs
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Infinity

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix Metric Function
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitProof

/-- A fixed point is eventually avoided at infinity. -/
theorem eventually_ne_cobounded (w : ℂ) : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ w := by
  change ({w} : Set ℂ)ᶜ ∈ cobounded ℂ
  exact isCompact_singleton.isBounded

/-- Division by a linear factor, with the derivative filling its zero. -/
noncomputable def divideAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (w : ℂ) : ℂ → E :=
  update (fun z => (z - w)⁻¹ • f z) w (deriv f w)

theorem divideAt_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {w z : ℂ} (hz : z ≠ w) : divideAt f w z = (z - w)⁻¹ • f z := by
  simp [divideAt, hz]

theorem divideAt_differentiableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {U : Set ℂ} {w : ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hw : w ∈ U → f w = 0) :
    DifferentiableOn ℂ (divideAt f w) U := by
  classical
  by_cases hwU : w ∈ U
  · have heq : divideAt f w = dslope f w := by
      funext z
      by_cases hzw : z = w
      · subst z
        simp [divideAt]
      · simp [divideAt_eq hzw, dslope_of_ne _ hzw, slope, hw hwU]
    rw [heq]
    exact (Complex.differentiableOn_dslope (hU.mem_nhds hwU)).mpr hf
  · have hd : DifferentiableOn ℂ (fun z => (z - w)⁻¹ • f z) U :=
      ((differentiableOn_id.sub_const w).inv (fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hwU))).smul hf
    exact hd.congr (fun z hz => divideAt_eq (ne_of_mem_of_not_mem hz hwU))

/-- The divided row vanishes at infinity. -/
theorem divideAt_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a : E} (hf : Tendsto f (cobounded ℂ) (𝓝 a)) (w : ℂ) :
    Tendsto (divideAt f w) (cobounded ℂ) (𝓝 0) := by
  have hsub : Tendsto (fun z : ℂ => z - w) (cobounded ℂ) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono (fun z => norm_sub_norm_le z w)
      (tendsto_atTop_add_const_right (cobounded ℂ) (-‖w‖) tendsto_norm_cobounded_atTop)
  have hi := (tendsto_inv₀_cobounded (α := ℂ)).comp hsub
  have hlim := hi.smul hf
  simp only [zero_smul] at hlim
  exact hlim.congr' ((eventually_ne_cobounded w).mono fun z hz => (divideAt_eq hz).symm)

/-- Division at a common zero preserves the overlap equations. -/
theorem row_divide {ι : Type} {c : Cover ι} {m : ℕ} {T : Transition c m}
    {a : Fin m → ℂ} {h : ι → ℂ → Fin m → ℂ} (hh : T.IsRow a h)
    {w : ℂ} (hzero : ∀ i, w ∈ c.U i → h i w = 0) :
    T.IsRow 0 (fun i => divideAt (h i) w) := by
  have hd : ∀ i, DifferentiableOn ℂ (divideAt (h i) w) (c.U i) :=
    fun i => divideAt_differentiableOn (c.isOpen i) (hh.holo i) (hzero i)
  refine ⟨hd, ?_, divideAt_infty hh.infty w⟩
  intro i j z hz
  have heq : ∀ y ∈ c.U i ∩ c.U j, y ≠ w →
      divideAt (h i) w y ᵥ* T.Q i j y = divideAt (h j) w y := by
    intro y hy hyw
    rw [divideAt_eq hyw, divideAt_eq hyw, Matrix.smul_vecMul, hh.rel i j y hy]
  by_cases hzw : z = w
  · subst z
    have hci := (hd i).continuousOn.continuousAt ((c.isOpen i).mem_nhds hz.1)
    have hcj := (hd j).continuousOn.continuousAt ((c.isOpen j).mem_nhds hz.2)
    have hcQ := (T.holo i j).continuousOn.continuousAt
      ((c.isOpen i).inter (c.isOpen j) |>.mem_nhds hz)
    have hcl : ContinuousAt (fun y => divideAt (h i) w y ᵥ* T.Q i j y) w := by
      fun_prop
    have hleft : Tendsto (fun y => divideAt (h i) w y ᵥ* T.Q i j y) (𝓝[≠] w)
        (𝓝 (divideAt (h i) w w ᵥ* T.Q i j w)) :=
      hcl.tendsto.mono_left nhdsWithin_le_nhds
    apply tendsto_nhds_unique hleft
    apply (hcj.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((c.isOpen i).inter (c.isOpen j) |>.mem_nhds hz)] with y hyw hy
    exact (heq y hy hyw).symm
  · exact heq z hz hzw

/-- If uniqueness holds, a row which vanishes at one point has zero value at infinity. -/
theorem row_infty_zero_of_zero {ι : Type} {c : Cover ι} {m : ℕ} {T : Transition c m}
    (h0 : ∀ h, T.IsRow 0 h → ∀ i, ∀ z ∈ c.U i, h i z = 0)
    {a : Fin m → ℂ} {h : ι → ℂ → Fin m → ℂ} (hh : T.IsRow a h)
    {i : ι} {w : ℂ} (hw : w ∈ c.U i) (hzw : h i w = 0) : a = 0 := by
  have hzero : ∀ j, w ∈ c.U j → h j w = 0 := by
    intro j hj
    rw [← hh.rel i j w ⟨hw, hj⟩, hzw]
    simp
  have hdivzero := h0 _ (row_divide hh hzero)
  have he : ∀ᶠ z in cobounded ℂ, h c.top z = 0 := by
    filter_upwards [c.top_mem, eventually_ne_cobounded w] with z hz hzne
    have hk := hdivzero c.top z hz
    rw [divideAt_eq hzne] at hk
    exact (smul_eq_zero.mp hk).resolve_left (inv_ne_zero (sub_ne_zero.mpr hzne))
  exact tendsto_nhds_unique hh.infty (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm he))

#print axioms row_infty_zero_of_zero

end CatalanCore.Uniform.Decay.Machine.RH.LimitProof

