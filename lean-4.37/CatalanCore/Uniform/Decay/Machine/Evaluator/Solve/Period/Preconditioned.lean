module

public import CatalanCore.Uniform.Decay.Class.CurveSignKrawczyk
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period
open CatalanCore.Uniform.Decay.CurveSign

open Metric Set
open scoped BigOperators Matrix NNReal

private abbrev Vec (n : ℕ) := Fin n → ℝ

private noncomputable def diagMap {n : ℕ} (r : Vec n) : Vec n →L[ℝ] Vec n :=
  ContinuousLinearMap.pi fun i ↦ r i • ContinuousLinearMap.proj i

private theorem diagMap_apply {n : ℕ} (r x : Vec n) (i : Fin n) :
    diagMap r x i = r i * x i := by
  simp [diagMap, smul_eq_mul]

private noncomputable def matrixCLM {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) :
    Vec n →L[ℝ] Vec n :=
  ContinuousLinearMap.pi fun i ↦ ∑ j, Y i j • ContinuousLinearMap.proj j

private theorem matrixCLM_apply {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ)
    (x : Vec n) (i : Fin n) :
    matrixCLM Y x i = ∑ j, Y i j * x j := by
  simp [matrixCLM, smul_eq_mul]

private theorem diagMap_single {n : ℕ} (r : Vec n) (j : Fin n) :
    diagMap r (Pi.single j 1) = r j • (Pi.single j 1 : Vec n) := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [diagMap_apply]
  · simp [diagMap_apply, Pi.single_eq_of_ne hi, Pi.smul_apply]

private theorem linear_apply_eq_row_sum {n : ℕ} (A : Vec n →L[ℝ] ℝ) (x : Vec n) :
    A x = ∑ j, A (Pi.single j 1) * x j := by
  have expand : (∑ j, x j • (Pi.single j 1 : Vec n)) = x := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j h
      simp [Pi.single_eq_of_ne h.symm]
  calc
    A x = A (∑ j, x j • (Pi.single j 1 : Vec n)) := congrArg A expand.symm
    _ = ∑ j, A (Pi.single j 1) * x j := by simp [map_sum, smul_eq_mul, mul_comm]

private theorem opNorm_le_row_sum {n : ℕ} (A : Vec n →L[ℝ] ℝ) {b : Vec n}
    (hb : ∀ j, |A (Pi.single j 1)| ≤ b j) :
    ‖A‖ ≤ ∑ j, b j := by
  apply A.opNorm_le_bound (Finset.sum_nonneg fun j _ ↦ (abs_nonneg _).trans (hb j))
  intro x
  rw [Real.norm_eq_abs, linear_apply_eq_row_sum]
  calc
    |∑ j, A (Pi.single j 1) * x j| ≤ ∑ j, |A (Pi.single j 1)| * |x j| := by
      simpa only [abs_mul] using
        Finset.abs_sum_le_sum_abs (fun j ↦ A (Pi.single j 1) * x j) Finset.univ
    _ ≤ ∑ j, b j * ‖x‖ :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul (hb j)
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j)
        (abs_nonneg _) ((abs_nonneg _).trans (hb j))
    _ = (∑ j, b j) * ‖x‖ := (Finset.sum_mul _ _ _).symm

private theorem unitBox_fixedPoint {n : ℕ} {G : Vec n → Vec n}
    {L : Vec n → (Vec n →L[ℝ] Vec n)} {defect row : Vec n} {q : ℝ≥0}
    (hq : q < 1)
    (hderiv : ∀ x ∈ closedBall (0 : Vec n) 1,
      HasFDerivWithinAt G (L x) (closedBall 0 1) x)
    (hrow : ∀ x ∈ closedBall (0 : Vec n) 1, ∀ i,
      ‖(ContinuousLinearMap.proj i).comp (L x)‖ ≤ row i)
    (hdefect : ∀ i, |G 0 i| ≤ defect i)
    (hqrow : ∀ i, row i ≤ q)
    (hstrict : ∀ i, defect i + row i < 1) :
    ∃! x, x ∈ closedBall (0 : Vec n) 1 ∧ G x = x := by
  let box := closedBall (0 : Vec n) 1
  have hbox : Convex ℝ box := convex_closedBall _ _
  have hzero : (0 : Vec n) ∈ box := mem_closedBall_zero_iff.mpr (by simp)
  have hmaps : MapsTo G box box := by
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    have hd : ∀ z ∈ box, HasFDerivWithinAt (fun w ↦ G w i)
        ((ContinuousLinearMap.proj i).comp (L z)) box z := by
      intro z hz
      let project : Vec n →L[ℝ] ℝ := ContinuousLinearMap.proj i
      exact project.hasFDerivAt.comp_hasFDerivWithinAt z (hderiv z hz)
    have hm := hbox.norm_image_sub_le_of_norm_hasFDerivWithin_le hd
      (fun z hz ↦ hrow z hz i) hzero hx
    have hr : 0 ≤ row i := (norm_nonneg _).trans (hrow 0 hzero i)
    rw [Real.norm_eq_abs, sub_zero] at hm
    have hxnorm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    rw [Real.norm_eq_abs]
    apply le_of_lt
    calc
      |G x i| ≤ |G x i - G 0 i| + |G 0 i| := by
        simpa using abs_add_le (G x i - G 0 i) (G 0 i)
      _ ≤ row i * ‖x‖ + defect i := add_le_add hm (hdefect i)
      _ ≤ row i * 1 + defect i :=
        add_le_add (mul_le_mul_of_nonneg_left hxnorm hr) le_rfl
      _ < 1 := by simpa [add_comm] using hstrict i
  have hL : ∀ x ∈ box, ‖L x‖₊ ≤ q := by
    intro x hx
    change ‖L x‖ ≤ (q : ℝ)
    apply (L x).opNorm_le_bound q.coe_nonneg
    intro v
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg q.coe_nonneg (norm_nonneg v))).mpr
    intro i
    let A : Vec n →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (L x)
    have hA : ‖A‖ ≤ (q : ℝ) := (hrow x hx i).trans (hqrow i)
    exact A.le_of_opNorm_le hA v
  have hLip : LipschitzOnWith q G box :=
    Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hderiv hL hbox
  let T := hmaps.restrict G box box
  have hC : ContractingWith q T := ⟨hq, fun x y ↦ hLip x.property y.property⟩
  obtain ⟨x, hx, hfix, _, _⟩ := hC.exists_fixedPoint'
    isClosed_closedBall.isComplete hmaps hzero (edist_ne_top _ _)
  refine ⟨x, ⟨hx, hfix⟩, ?_⟩
  intro y hy
  have hy' : Function.IsFixedPt T ⟨y, hy.1⟩ := Subtype.ext hy.2
  have hx' : Function.IsFixedPt T ⟨x, hx⟩ := Subtype.ext hfix
  exact congrArg Subtype.val (hC.fixedPoint_unique' hy' hx')

def defectCheck {n : ℕ} (C : KrawczykCert n) (defect : Fin n → RatInterval) : Bool :=
  ((List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦
    decide ((∑ k, C.leftInverse i k * C.preconditioner k j) = if i = j then 1 else 0)) &&
  decide (0 ≤ C.contraction ∧ C.contraction < 1) &&
  (List.finRange n).all fun i ↦ decide (0 < C.radius i ∧ C.rowBound i ≤ C.contraction ∧
    (defect i).magnitude / C.radius i + C.rowBound i < 1)

theorem defectCheck_spec {n : ℕ} {C : KrawczykCert n} {defect : Fin n → RatInterval}
    (checked : defectCheck C defect = true) :
    C.leftInverse * C.preconditioner = 1 ∧ 0 ≤ C.contraction ∧ C.contraction < 1 ∧
    ∀ i, 0 < C.radius i ∧ C.rowBound i ≤ C.contraction ∧
      (defect i).magnitude / C.radius i + C.rowBound i < 1 := by
  simp only [defectCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at checked
  obtain ⟨⟨entries, contraction⟩, rows⟩ := checked
  refine ⟨Matrix.ext ?_, contraction.1, contraction.2, rows⟩
  intro i j
  simpa only [Matrix.mul_apply, Matrix.one_apply] using entries i j

/-- A checked Krawczyk box contains a unique zero of the exact continuous
normalization map. The enclosures are bound to the map and its derivative. -/
theorem defectCheck_sound {n : ℕ} {C : KrawczykCert n} (defect : Fin n → RatInterval)
    (checked : defectCheck C defect = true)
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (D : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (derivative : ∀ x ∈ C.carrier, HasFDerivWithinAt F (D x) C.carrier x)
    (residual : ∀ i, (defect i).Contains (∑ k, (C.preconditioner i k : ℝ) * F C.realCentre k))
    (jacobian : ∀ x ∈ C.carrier, ∀ i j,
      (C.jacobian i j).Contains (D x (Pi.single j 1) i)) :
    ∃! x : Fin n → ℝ, x ∈ C.carrier ∧ F x = 0 := by
  obtain ⟨hInverse, hq0, hq1, hrows⟩ := defectCheck_spec checked
  let r : Vec n := fun i ↦ (C.radius i : ℝ)
  have hr : ∀ i, 0 < r i := fun i ↦ Rat.cast_pos.mpr (hrows i).1
  let q : ℝ≥0 := ⟨(C.contraction : ℝ), Rat.cast_nonneg.mpr hq0⟩
  have hq : q < 1 := by
    change (C.contraction : ℝ) < (1 : ℝ)
    exact_mod_cast hq1
  let box := closedBall (0 : Vec n) 1
  let scale := diagMap r
  let unscale := diagMap fun i ↦ (r i)⁻¹
  let Y := C.preconditioner.map (Rat.castHom ℝ)
  let Ylin := matrixCLM Y
  let param := fun x : Vec n ↦ C.realCentre + scale x
  let coordinates := fun x : Vec n ↦ unscale (x - C.realCentre)
  have hparam : MapsTo param box C.carrier := by
    intro x hx i
    have hxiNorm : |x i| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    have hxi : |x i| ≤ 1 := hxiNorm.trans (mem_closedBall_zero_iff.mp hx)
    change |C.realCentre i + scale x i - C.realCentre i| ≤ r i
    rw [add_sub_cancel_left, show scale x i = r i * x i from diagMap_apply r x i,
      abs_mul, abs_of_pos (hr i)]
    simpa using mul_le_mul_of_nonneg_left hxi (hr i).le
  have hcoord : MapsTo coordinates C.carrier box := by
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs]
    change |unscale (x - C.realCentre) i| ≤ 1
    rw [show unscale (x - C.realCentre) i = (r i)⁻¹ * (x i - C.realCentre i)
      from diagMap_apply _ _ _, abs_mul, abs_of_pos (inv_pos.mpr (hr i)),
      inv_mul_eq_div]
    exact (div_le_iff₀ (hr i)).2 (by simpa using hx i)
  have hright : ∀ x, param (coordinates x) = x := by
    intro x
    funext i
    change C.realCentre i + scale (unscale (x - C.realCentre)) i = x i
    simp only [scale, unscale, diagMap_apply, Pi.sub_apply]
    rw [← mul_assoc, mul_inv_cancel₀ (hr i).ne', one_mul]
    ring
  have hparam0 : param 0 = C.realCentre := by simp [param]
  let G := fun x : Vec n ↦ x - unscale (Ylin (F (param x)))
  let L := fun x : Vec n ↦ ContinuousLinearMap.id ℝ (Vec n) -
    unscale.comp (Ylin.comp ((D (param x)).comp scale))
  have hG : ∀ x ∈ box, HasFDerivWithinAt G (L x) box x := by
    intro x hx
    have hP : HasFDerivWithinAt param scale box x :=
      scale.hasFDerivAt.hasFDerivWithinAt.const_add _
    have hF := (derivative (param x) (hparam hx)).comp x hP hparam
    have hY := Ylin.hasFDerivAt.comp_hasFDerivWithinAt x hF
    have hU := unscale.hasFDerivAt.comp_hasFDerivWithinAt x hY
    exact (hasFDerivWithinAt_id x box).sub hU
  have hentry (x : Vec n) (i j : Fin n) :
      L x (Pi.single j 1) i =
        ((if i = j then 1 else 0) -
          ∑ k, (C.preconditioner i k : ℝ) * D (param x) (Pi.single j 1) k) *
          r j / r i := by
    change (Pi.single j 1 : Vec n) i -
      unscale (Ylin (D (param x) (scale (Pi.single j 1)))) i = _
    rw [show scale (Pi.single j 1) = r j • (Pi.single j 1 : Vec n) from diagMap_single r j]
    simp only [unscale, Ylin, diagMap_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      matrixCLM_apply]
    change (Pi.single j 1 : Vec n) i -
      (r i)⁻¹ * (r j * ∑ k, (C.preconditioner i k : ℝ) * D (param x) (Pi.single j 1) k) = _
    by_cases h : i = j
    · subst j
      simp only [Pi.single_eq_same, eq_self, ite_eq_left trivial]
      field_simp [(hr i).ne']
      <;> ring
    · simp only [Pi.single_eq_of_ne h, ite_eq_right h]
      ring
  have hrow : ∀ x ∈ box, ∀ i, ‖(ContinuousLinearMap.proj i).comp (L x)‖ ≤
      (C.rowBound i : ℝ) := by
    intro x hx i
    have h := opNorm_le_row_sum ((ContinuousLinearMap.proj i).comp (L x))
      (b := fun j ↦ (C.error i j).magnitude * r j / r i) (by
        intro j
        change |L x (Pi.single j 1) i| ≤ (C.error i j).magnitude * r j / r i
        rw [hentry, abs_div, abs_mul, abs_of_pos (hr i), abs_of_pos (hr j)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (RatInterval.abs_le_magnitude (C.error_contains (jacobian _ (hparam hx)) i j))
            (hr j).le) (hr i).le)
    simpa [KrawczykCert.rowBound, r, Rat.cast_sum] using h
  have hdefect : ∀ i, |G 0 i| ≤ ((defect i).magnitude : ℝ) / r i := by
    intro i
    change |0 - unscale (Ylin (F (param 0))) i| ≤ _
    rw [hparam0, zero_sub, abs_neg]
    simp only [unscale, Ylin, diagMap_apply, matrixCLM_apply, inv_mul_eq_div,
      abs_div, abs_of_pos (hr i)]
    exact div_le_div_of_nonneg_right (RatInterval.abs_le_magnitude (residual i))
      (hr i).le
  have hyrows : ∀ i, (C.rowBound i : ℝ) ≤ (q : ℝ) :=
    fun i ↦ Rat.cast_le.mpr (hrows i).2.1
  have hstrict : ∀ i, ((defect i).magnitude : ℝ) / r i + (C.rowBound i : ℝ) < 1 := by
    intro i
    change ((defect i).magnitude : ℝ) / (C.radius i : ℝ) + (C.rowBound i : ℝ) < 1
    exact_mod_cast (hrows i).2.2
  obtain ⟨x, hx, unique⟩ := unitBox_fixedPoint hq hG hrow hdefect hyrows hstrict
  have cancelY : ∀ v : Vec n, unscale (Ylin v) = 0 → v = 0 := by
    intro v hv
    have hY : Y *ᵥ v = 0 := by
      funext i
      have hi := congrFun hv i
      simp only [unscale, diagMap_apply, Pi.zero_apply] at hi
      have hv' := (mul_eq_zero.mp hi).resolve_left (inv_ne_zero (hr i).ne')
      simpa [Ylin, matrixCLM_apply, Matrix.mulVec, dotProduct] using hv'
    let W := C.leftInverse.map (Rat.castHom ℝ)
    have hI : W * Y = 1 := by
      change C.leftInverse.map (Rat.castHom ℝ) * C.preconditioner.map (Rat.castHom ℝ) = 1
      rw [← Matrix.map_mul (f := Rat.castHom ℝ), hInverse]
      exact Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _)
    calc
      v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (W * Y) *ᵥ v := by rw [hI]
      _ = W *ᵥ (Y *ᵥ v) := (Matrix.mulVec_mulVec v W Y).symm
      _ = 0 := by rw [hY, Matrix.mulVec_zero]
  have hFx : F (param x) = 0 := cancelY _ (sub_eq_self.mp hx.2)
  refine ⟨param x, ⟨hparam hx.1, hFx⟩, ?_⟩
  intro y hy
  have hy' : coordinates y = x := unique _ ⟨hcoord hy.1, by
    simp [G, hright, hy.2]⟩
  exact (hright y).symm.trans (congrArg param hy')

#print axioms defectCheck_sound
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period
