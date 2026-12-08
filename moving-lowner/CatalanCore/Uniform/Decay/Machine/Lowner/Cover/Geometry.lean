module

public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Tactic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Set Complex

/-- The ordinary open upper half-plane; this is the normalized cover itself. -/
def upper : Set ℂ := {w | 0 < w.im}

noncomputable def deck (w : ℂ) : ℂ := -w⁻¹
noncomputable def projection (ξ η : ℝ) (w : ℂ) : ℂ :=
  (ξ : ℂ) + ((η/2 : ℝ) : ℂ) * (w - w⁻¹)
noncomputable def tipRoot (η : ℝ) (w : ℂ) : ℂ :=
  ((η/2 : ℝ) : ℂ) * (w + w⁻¹)

@[simp] theorem I_mem_upper : I ∈ upper := by simp [upper]

theorem upper_open : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

theorem upper_convex : Convex ℝ upper := convex_halfSpace_im_gt 0

theorem upper_simplyConnected : IsSimplyConnected upper := by
  letI := upper_convex.contractibleSpace ⟨I, I_mem_upper⟩
  exact SimplyConnectedSpace.ofContractible _

theorem upper_ne_zero {w : ℂ} (hw : w ∈ upper) : w ≠ 0 := by
  intro he
  simpa [he, upper] using hw

theorem deck_mem_upper {w : ℂ} (hw : w ∈ upper) : deck w ∈ upper := by
  have hp := Complex.normSq_pos.mpr (upper_ne_zero hw)
  change 0 < (deck w).im
  simpa only [deck, Complex.neg_im, Complex.inv_im, neg_div, neg_neg] using div_pos hw hp

@[simp] theorem deck_deck (w : ℂ) : deck (deck w) = w := by simp [deck]
@[simp] theorem deck_I : deck I = I := by simp [deck]

@[simp] theorem projection_deck (ξ η : ℝ) (w : ℂ) :
    projection ξ η (deck w) = projection ξ η w := by
  simp only [projection, deck, inv_neg, inv_inv]
  ring

@[simp] theorem tipRoot_deck (η : ℝ) (w : ℂ) :
    tipRoot η (deck w) = -tipRoot η w := by
  simp only [tipRoot, deck, inv_neg, inv_inv]
  ring

theorem projection_im (ξ η : ℝ) (w : ℂ) :
    (projection ξ η w).im = (η/2) * (w.im + w.im / Complex.normSq w) := by
  simp only [projection, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.sub_im, Complex.inv_im]
  ring

theorem projection_mem_upper (ξ : ℝ) {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : w ∈ upper) :
    projection ξ η w ∈ upper := by
  change 0 < (projection ξ η w).im
  rw [projection_im]
  exact mul_pos (by linarith) (add_pos hw (div_pos hw (Complex.normSq_pos.mpr (upper_ne_zero hw))))

@[simp] theorem projection_I (ξ η : ℝ) : projection ξ η I = (ξ : ℂ) + (η : ℂ)*I := by
  simp only [projection, Complex.inv_I]
  push_cast
  ring

@[simp] theorem tipRoot_I (η : ℝ) : tipRoot η I = 0 := by simp [tipRoot]

/-- The nonreal quadratic radical is single-valued on the cover. -/
theorem tipRoot_sq (ξ η : ℝ) {w : ℂ} (hw : w ≠ 0) :
    tipRoot η w ^ 2 = (projection ξ η w - ξ)^2 + (η : ℂ)^2 := by
  unfold tipRoot projection
  push_cast
  field_simp
  <;> ring

theorem differentiableAt_deck {w : ℂ} (hw : w ∈ upper) : DifferentiableAt ℂ deck w :=
  ((differentiableAt_id.inv (upper_ne_zero hw)).neg)

theorem differentiableAt_projection (ξ η : ℝ) {w : ℂ} (hw : w ∈ upper) :
    DifferentiableAt ℂ (projection ξ η) w := by
  change DifferentiableAt ℂ (fun v : ℂ => (ξ : ℂ) + ((η/2 : ℝ) : ℂ) * (v-v⁻¹)) w
  have hw0 := upper_ne_zero hw
  fun_prop (disch := assumption)

theorem differentiableAt_tipRoot (η : ℝ) {w : ℂ} (hw : w ∈ upper) :
    DifferentiableAt ℂ (tipRoot η) w := by
  change DifferentiableAt ℂ (fun v : ℂ => ((η/2 : ℝ) : ℂ) * (v+v⁻¹)) w
  have hw0 := upper_ne_zero hw
  fun_prop (disch := assumption)
/-- Every real endpoint has a holomorphic principal square root on the upper cover. -/
theorem differentiableAt_realRoot (ξ : ℝ) {η : ℝ} (hη : 0 < η) (r : ℝ)
    {w : ℂ} (hw : w ∈ upper) :
    DifferentiableAt ℂ (fun w => Complex.sqrt (projection ξ η w - r)) w := by
  apply (Complex.differentiableAt_sqrt _).comp w ((differentiableAt_projection ξ η hw).sub_const (r : ℂ))
  apply Complex.mem_slitPlane_iff.mpr
  right
  have hh := projection_mem_upper ξ hη hw
  simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using ne_of_gt hh

#print axioms upper_simplyConnected
#print axioms projection_mem_upper
#print axioms tipRoot_sq
#print axioms differentiableAt_realRoot

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux


