module

public import CatalanCore.Uniform.Decay.Class.CurveSignKrawczyk

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.CurveSign Set
open scoped BigOperators

/- The row-norm argument is adapted from CurveSignKrawczyk.lean in this tree. -/
noncomputable def affineMatrixMap {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => ∑ j, Y i j • ContinuousLinearMap.proj j

theorem affineMatrixMap_apply {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin n) : affineMatrixMap Y x i=∑ j, Y i j*x j := by
  simp [affineMatrixMap,smul_eq_mul]

theorem affine_row_norm {n : ℕ} (A : (Fin n → ℝ) →L[ℝ] ℝ) {b : Fin n → ℝ}
    (hb : ∀ j, |A (Pi.single j 1)|≤b j) : ‖A‖≤∑ j,b j := by
  have hex (x : Fin n → ℝ) : (∑ j,x j • (Pi.single j 1 : Fin n → ℝ))=x := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply]
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j h
      simp [Pi.single_eq_of_ne h.symm]
  have hsum (x : Fin n → ℝ) : A x=∑ j,A (Pi.single j 1)*x j := by
    calc
      A x=A (∑ j,x j • (Pi.single j 1 : Fin n → ℝ)) := congrArg A (hex x).symm
      _ = _ := by simp [map_sum,smul_eq_mul,mul_comm]
  apply A.opNorm_le_bound (Finset.sum_nonneg fun j _ => (abs_nonneg _).trans (hb j))
  intro x
  rw [Real.norm_eq_abs,hsum]
  calc
    |∑ j,A (Pi.single j 1)*x j|≤∑ j,|A (Pi.single j 1)| *|x j| := by
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => A (Pi.single j 1)*x j) Finset.univ
    _ ≤ ∑ j,b j*‖x‖ := Finset.sum_le_sum fun j _ => mul_le_mul (hb j)
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j)
      (abs_nonneg _) ((abs_nonneg _).trans (hb j))
    _ = (∑ j,b j)*‖x‖ := (Finset.sum_mul _ _ _).symm

theorem affine_carrier_convex {n : ℕ} (C : KrawczykCert n) : Convex ℝ C.carrier := by
  have he : C.carrier=Set.pi Set.univ (fun i => Icc
      (C.realCentre i-(C.radius i : ℝ)) (C.realCentre i+(C.radius i : ℝ))) := by
    ext x
    simp only [KrawczykCert.carrier,mem_setOf_eq,mem_pi,mem_univ,true_implies,mem_Icc,abs_le]
    constructor <;> intro h i <;> obtain ⟨h1,h2⟩ := h i <;> constructor <;> linarith
  rw [he]
  exact convex_pi fun i _ => convex_Icc _ _

theorem affine_error_bound_of_rows {n : ℕ} (C : KrawczykCert n)
    (hq0 : 0≤C.contraction) (hq1 : C.contraction<1)
    (hrows : ∀ i,C.rowBound i≤C.contraction) {r : ℚ} (hr : 0<r) (hR : ∀ i,C.radius i=r)
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (D : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (hD : ∀ x∈C.carrier,HasFDerivWithinAt F (D x) C.carrier x)
    (hJ : ∀ x∈C.carrier,∀ i j,(C.jacobian i j).Contains (D x (Pi.single j 1) i))
    {x p : Fin n → ℝ} (hx : x∈C.carrier) (hp : p∈C.carrier) (hzero : F x=0)
    {ε : ℝ} (hres : ‖affineMatrixMap (C.preconditioner.map (Rat.castHom ℝ)) (F p)‖≤ε) :
    ‖x-p‖≤ε/(1-(C.contraction : ℝ)) := by
  let Y := affineMatrixMap (C.preconditioner.map (Rat.castHom ℝ))
  let T := fun z => z-Y (F z)
  let L := fun z => ContinuousLinearMap.id ℝ (Fin n → ℝ)-Y.comp (D z)
  have hder : ∀ z∈C.carrier,HasFDerivWithinAt T (L z) C.carrier z := by
    intro z hz
    exact (hasFDerivWithinAt_id z C.carrier).sub (Y.hasFDerivAt.comp_hasFDerivWithinAt z (hD z hz))
  have hbound : ∀ z∈C.carrier,‖L z‖≤(C.contraction : ℝ) := by
    intro z hz
    have hq : (0 : ℝ)≤(C.contraction : ℝ) := Rat.cast_nonneg.mpr hq0
    apply (L z).opNorm_le_bound hq
    intro v
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hq (norm_nonneg v))).mpr
    intro i
    let A := (ContinuousLinearMap.proj i).comp (L z)
    have he (j : Fin n) : A (Pi.single j 1)=
        (if i=j then 1 else 0)-∑ k,(C.preconditioner i k : ℝ)*D z (Pi.single j 1) k := by
      change (Pi.single j 1 : Fin n → ℝ) i-Y (D z (Pi.single j 1)) i=_
      rw [affineMatrixMap_apply]
      simp [Matrix.map_apply,Pi.single_apply]
    have hn : ‖A‖≤∑ j,((C.error i j).magnitude : ℝ) := affine_row_norm A (fun j => by
      rw [he]
      exact RatInterval.abs_le_magnitude (C.error_contains (hJ z hz) i j))
    have heq : (∑ j,((C.error i j).magnitude : ℝ))=(C.rowBound i : ℝ) := by
      simp [KrawczykCert.rowBound,hR,ne_of_gt hr]
    have hb := hn.trans (heq.le.trans (Rat.cast_le.mpr (hrows i)))
    exact A.le_of_opNorm_le hb v
  have hm := (affine_carrier_convex C).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hder hbound hx hp
  have hTx : T x=x := by simp [T,hzero]
  have hTp : ‖T p-p‖≤ε := by simpa [T,sub_sub_cancel_left,norm_neg,Y] using hres
  have htriangle : ‖x-p‖≤(C.contraction : ℝ)*‖x-p‖+ε := by
    calc
      ‖x-p‖≤‖x-T p‖+‖T p-p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (C.contraction : ℝ)*‖x-p‖+ε := add_le_add (by simpa only [hTx,norm_sub_rev] using hm) hTp
  have hq1r : (C.contraction : ℝ)<1 := by exact_mod_cast hq1
  apply (le_div_iff₀ (sub_pos.mpr hq1r)).mpr
  nlinarith

#print axioms affine_error_bound_of_rows
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
