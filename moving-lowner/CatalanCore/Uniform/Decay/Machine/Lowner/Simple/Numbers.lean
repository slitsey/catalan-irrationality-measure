module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Instances
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Row2.Value

structure CoordinateBounds (r : CoordinateRanges) (v : Coordinates) : Prop where
  v_box : (r.vLo:ℝ) ≤ v.v ∧ v.v ≤ r.vHi
  A_box : (r.ALo:ℝ) ≤ v.A ∧ v.A ≤ r.AHi
  xi_box : (r.xiLo:ℝ) ≤ v.xi ∧ v.xi ≤ r.xiHi
  eta_box : (r.etaLo:ℝ) ≤ v.eta ∧ v.eta ≤ r.etaHi

theorem coordinate_bounds (p : Parameters) (b : RootBracket p) (r : CoordinateRanges)
    (h : CoordinateCertificate p b r) {t : ℝ} (ht : t ∈ Set.Icc (b.lo:ℝ) b.hi) :
    CoordinateBounds r (coordinates p t) := by
  have hball : ∀ i : Fin 1, (rootBall b).Holds ((fun _ => t) i) := by
    intro i
    unfold rootBall sqrtBall Ball.Holds
    push_cast
    apply abs_le.mpr
    constructor <;> linarith [ht.1,ht.2]
  have ev := Expressions.evals p r t
  have hv := NumericExpr.sound hball (Expressions.v p r) h.v_valid
  have hA := NumericExpr.sound hball (Expressions.A p r) h.A_valid
  have hx := NumericExpr.sound hball (Expressions.xi p r) h.xi_valid
  have he := NumericExpr.sound hball (Expressions.eta p r) h.eta_valid
  rw [ev.2.2.2.1] at hv
  rw [ev.2.2.2.2.1] at hA
  rw [ev.2.2.2.2.2.1] at hx
  rw [ev.2.2.2.2.2.2.2] at he
  exact ⟨centered_bounds hv,centered_bounds hA,centered_bounds hx,centered_bounds he⟩

namespace Parameters
def right1 (p : Parameters) : ℚ := -4+3*p.k+2*p.b+p.d
def right2 (p : Parameters) : ℚ := -6+3*p.k+p.b
def right3 (p : Parameters) : ℚ := -4+p.k
end Parameters

theorem right_expansion (p : Parameters) (v t : ℝ) :
    p.N v (1+t) = p.N v 1+(p.right1:ℝ)*t+(p.right2:ℝ)*t^2+(p.right3:ℝ)*t^3-t^4 := by
  unfold Parameters.N Parameters.n0 Parameters.right1 Parameters.right2 Parameters.right3
  push_cast
  ring

theorem negative_on_right (p : Parameters) (v : ℝ)
    (h0 : p.N v 1 < 0) (h1 : p.right1 ≤ 0) (h2 : p.right2 ≤ 0) (h3 : p.right3 ≤ 0) :
    ∀ z : ℝ, 1 ≤ z → p.N v z < 0 := by
  intro z hz
  have ht : 0 ≤ z-1 := by linarith
  have h1' : (p.right1:ℝ) ≤ 0 := by exact_mod_cast h1
  have h2' : (p.right2:ℝ) ≤ 0 := by exact_mod_cast h2
  have h3' : (p.right3:ℝ) ≤ 0 := by exact_mod_cast h3
  have he := right_expansion p v (z-1)
  rw [show 1+(z-1)=z by ring] at he
  have ha := mul_nonpos_of_nonpos_of_nonneg h1' ht
  have hb := mul_nonpos_of_nonpos_of_nonneg h2' (sq_nonneg (z-1))
  have hc := mul_nonpos_of_nonpos_of_nonneg h3' (pow_nonneg ht 3)
  linarith [pow_nonneg ht 4]

structure RightCertificate (p : Parameters) (r : CoordinateRanges) : Prop where
  first : -1+p.k+p.b+p.d+r.vHi < 0
  coeff1 : p.right1 ≤ 0
  coeff2 : p.right2 ≤ 0
  coeff3 : p.right3 ≤ 0

theorem certified_negative (p : Parameters) (r : CoordinateRanges) (v : Coordinates)
    (hb : CoordinateBounds r v) (h : RightCertificate p r) :
    ∀ z : ℝ, 1 ≤ z → p.N v.v z < 0 := by
  apply negative_on_right p v.v _ h.coeff1 h.coeff2 h.coeff3
  have hf : (-1:ℝ)+p.k+p.b+p.d+r.vHi < 0 := by exact_mod_cast h.first
  have hv := hb.v_box.2
  unfold Parameters.N Parameters.n0
  norm_num
  linarith

namespace Rows
theorem row11Right : RightCertificate row11 row11Ranges := by constructor <;> decide +kernel
theorem row15Right : RightCertificate row15 row15Ranges := by constructor <;> decide +kernel

theorem row11_numbers : ∃ v : Coordinates, Shape row11 v ∧ CoordinateBounds row11Ranges v ∧
    ∀ z : ℝ, 1 ≤ z → row11.N v.v z < 0 := by
  obtain ⟨t,ht,hshape⟩ := row11_shape
  have hb := coordinate_bounds row11 row11Bracket row11Ranges row11Certificate ht
  exact ⟨coordinates row11 t,hshape,hb,certified_negative row11 row11Ranges _ hb row11Right⟩

theorem row15_numbers : ∃ v : Coordinates, Shape row15 v ∧ CoordinateBounds row15Ranges v ∧
    ∀ z : ℝ, 1 ≤ z → row15.N v.v z < 0 := by
  obtain ⟨t,ht,hshape⟩ := row15_shape
  have hb := coordinate_bounds row15 row15Bracket row15Ranges row15Certificate ht
  exact ⟨coordinates row15 t,hshape,hb,certified_negative row15 row15Ranges _ hb row15Right⟩
#print axioms row11_numbers
#print axioms row15_numbers
end Rows
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple
