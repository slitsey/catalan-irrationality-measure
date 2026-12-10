module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Model
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Geometry
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrameGerms

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Matrix Metric Bornology CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem exterior_interval_index {P : Parameters} (C : Curve P) {R : ℝ}
    (hL : -C.uL ≤ R) (hM : C.m₂ ≤ R) (I : Fin 9) {x : ℝ}
    (hx : x ∈ C.interval I) (hz : (x : ℂ) ∈ exterior R) : I = 0 ∨ I = 8 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := C.order
  fin_cases I
  all_goals first | exact Or.inl rfl | exact Or.inr rfl | skip
  all_goals
    exfalso
    apply real_interval_not_exterior C hL hM ?_ hz
    simp [Ends.interval] at hx
    obtain ⟨hxl, hxu⟩ := hx
    constructor <;> linarith

theorem model_row {P : Parameters} (C : Curve P) {R : ℝ} (hR : 0 < R)
    (hL : -C.uL ≤ R) (hM : C.m₂ ≤ R) (o : Offset P) (parity : Fin 2) (κ t : ℂ)
    (v : ℤ) (r : Fin 4) :
    ModelRowOn C.toEnds v (exterior R) (weights P o parity κ t) (fun a z => model v z r a) := by
  constructor
  · intro a z hz
    exact (SimpleEnd.frame_entry_analytic (model_analytic v (exterior_nonzero hR.le hz.1)) r a).differentiableAt.differentiableWithinAt
  · intro I x hx hxU a
    have hx0 := exterior_nonzero hR.le hxU
    have hA := SimpleEnd.frame_entry_analytic (model_analytic v hx0) r a
    refine ⟨fun z => model v z r a, hA, Eventually.of_forall (fun z => ⟨fun _ => rfl, fun _ => ?_⟩)⟩
    rcases exterior_interval_index C hL hM I hx hxU with rfl | rfl
    all_goals fin_cases a <;> simp [Ends.sheet, weights]
  · intro p hp hpin a
    exact False.elim (real_interval_not_exterior C hL hM (endOrder_inside C hp) hpin)
  · intro hzero a
    exact False.elim ((exterior_nonzero hR.le hzero) rfl)
  · intro _ a
    refine ⟨1, Eventually.of_forall (fun z hi => ?_)⟩
    by_cases hra : r = a
    · subst r
      fin_cases a <;> simp [model, norm_zpow, Real.rpow_intCast]
    · simp only [model, Matrix.diagonal_apply_ne _ hra, norm_zero, one_mul]
      exact zpow_nonneg (norm_nonneg z) _

theorem model_compact_bounds {ι : Type*} [Fintype ι] (v : ι → ℤ)
    {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) :
    ∃ B > (0 : ℝ), ∀ i z, z ∈ K → ‖model (v i) z‖ ≤ B ∧ ‖(model (v i) z)⁻¹‖ ≤ B := by
  classical
  have hz0 (z : ℂ) (hz : z ∈ K) : z ≠ 0 := by intro he; exact hK0 (he ▸ hz)
  have hc (i : ι) : ContinuousOn (model (v i)) K :=
    fun z hz => (model_analytic (v i) (hz0 z hz)).continuousAt.continuousWithinAt
  have hd (i : ι) : ContinuousOn (normalizer (v i)) K :=
    fun z hz => (normalizer_analytic (v i) (hz0 z hz)).continuousAt.continuousWithinAt
  choose A hA using (fun i => hK.exists_bound_of_continuousOn (hc i))
  choose D hD using (fun i => hK.exists_bound_of_continuousOn (hd i))
  let B : ℝ := 1 + ∑ i, (max (A i) 0 + max (D i) 0)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro i z hz
  have hs : max (A i) 0 + max (D i) 0 ≤ ∑ j, (max (A j) 0 + max (D j) 0) :=
    Finset.single_le_sum (f := fun j : ι => max (A j) 0 + max (D j) 0)
      (fun j _ => by positivity) (Finset.mem_univ i)
  have ha : A i ≤ B := by dsimp [B]; linarith [le_max_left (A i) 0, le_max_right (D i) 0]
  have hd' : D i ≤ B := by dsimp [B]; linarith [le_max_left (D i) 0, le_max_right (A i) 0]
  refine ⟨(hA i z hz).trans ha, ?_⟩
  rw [model_inverse _ (hz0 z hz)]
  exact (hD i z hz).trans hd'

#print axioms model_row
#print axioms model_compact_bounds

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
