module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.ValueBounds
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Row2.Value Set

structure ValueTargets where
  lowerD0 : ℚ
  rate : ℚ
  rho : ℚ
  loss : ℚ

structure NumericCertificate (p : Parameters) (b : RootBracket p) (r : CoordinateRanges)
    (d : ValueData) (t : ValueTargets) : Prop where
  D_valid : (ValueProgram.D0 p d).Valid (valueBoxes b r)
  probe_valid : (ValueProgram.U p d 4).Valid (valueBoxes b r)
  left_valid : (ValueProgram.U p d 5).Valid (valueBoxes b r)
  right_valid : (ValueProgram.U p d 6).Valid (valueBoxes b r)
  D_check : t.lowerD0 ≤ ((ValueProgram.D0 p d).enclose (valueBoxes b r)).c -
    ((ValueProgram.D0 p d).enclose (valueBoxes b r)).r
  probe_check : 2*(((ValueProgram.U p d 4).enclose (valueBoxes b r)).c+
    ((ValueProgram.U p d 4).enclose (valueBoxes b r)).r) ≤ t.rho
  left_check : ((ValueProgram.U p d 5).enclose (valueBoxes b r)).c+
    ((ValueProgram.U p d 5).enclose (valueBoxes b r)).r < 0
  right_check : 0 < ((ValueProgram.U p d 6).enclose (valueBoxes b r)).c-
    ((ValueProgram.U p d 6).enclose (valueBoxes b r)).r
  junction_order : d.left < d.right
  junction_left : d.right < -p.g
  height : 0 < d.left+(p.g+(1+p.e)/2)/2
  loss_pos : 0 < t.loss
  rate_check : t.rate ≤ t.lowerD0-p.a*t.loss

 theorem certified_endpoints (p : Parameters) (b : RootBracket p) (r : CoordinateRanges)
    (d : ValueData) (t : ValueTargets) (h : NumericCertificate p b r d t)
    (v : Coordinates) (hb : CoordinateBounds r v) (hs : (b.lo:ℝ) ≤ v.s ∧ v.s ≤ b.hi) :
    (t.lowerD0:ℝ) ≤ simpleD0 p v ∧
    2*Primitive.U v.xi v.eta p.charges v.s ≤ t.rho ∧
    Primitive.U v.xi v.eta p.charges d.left < 0 ∧
    0 < Primitive.U v.xi v.eta p.charges d.right := by
  have hd := value_sound p b r hb hs (ValueProgram.D0 p d) h.D_valid
  have hp := value_sound p b r hb hs (ValueProgram.U p d 4) h.probe_valid
  have hl := value_sound p b r hb hs (ValueProgram.U p d 5) h.left_valid
  have hr := value_sound p b r hb hs (ValueProgram.U p d 6) h.right_valid
  rw [D0_eval] at hd
  rw [ValueProgram.U_eval] at hp hl hr
  change ((ValueProgram.U p d 4).enclose (valueBoxes b r)).Holds (Primitive.U v.xi v.eta p.charges v.s) at hp
  change ((ValueProgram.U p d 5).enclose (valueBoxes b r)).Holds (Primitive.U v.xi v.eta p.charges d.left) at hl
  change ((ValueProgram.U p d 6).enclose (valueBoxes b r)).Holds (Primitive.U v.xi v.eta p.charges d.right) at hr
  have hdc : (t.lowerD0:ℝ) ≤ (((ValueProgram.D0 p d).enclose (valueBoxes b r)).c:ℝ)-
    ((ValueProgram.D0 p d).enclose (valueBoxes b r)).r := by exact_mod_cast h.D_check
  have hpc : 2*((((ValueProgram.U p d 4).enclose (valueBoxes b r)).c:ℝ)+
    ((ValueProgram.U p d 4).enclose (valueBoxes b r)).r) ≤ (t.rho:ℝ) := by exact_mod_cast h.probe_check
  have hlc : ((((ValueProgram.U p d 5).enclose (valueBoxes b r)).c:ℝ)+
    ((ValueProgram.U p d 5).enclose (valueBoxes b r)).r) < 0 := by exact_mod_cast h.left_check
  have hrc : (0:ℝ) < (((ValueProgram.U p d 6).enclose (valueBoxes b r)).c:ℝ)-
    ((ValueProgram.U p d 6).enclose (valueBoxes b r)).r := by exact_mod_cast h.right_check
  exact ⟨hdc.trans (ball_bounds hd).1,by linarith [(ball_bounds hp).2],
    (ball_bounds hl).2.trans_lt hlc,hrc.trans_le (ball_bounds hr).1⟩

 theorem certified_junction (p : Parameters) (b : RootBracket p) (r : CoordinateRanges)
    (d : ValueData) (t : ValueTargets) (h : NumericCertificate p b r d t)
    (v : Coordinates) (hv : Shape p v) (hb : CoordinateBounds r v)
    (hs : (b.lo:ℝ) ≤ v.s ∧ v.s ≤ b.hi) :
    ∃ j : ℝ, j ∈ Ioo (d.left:ℝ) d.right ∧ j < -(p.g:ℝ) ∧
      Primitive.U v.xi v.eta p.charges j=0 ∧
      0 < j+(p.charges.map fun q => q.2*q.1).sum/2 := by
  obtain ⟨_,_,hl,hr⟩ := certified_endpoints p b r d t h v hb hs
  have hc := Primitive.U_continuous v.xi v.eta p.charges hv.eta_pos
  have ho : (d.left:ℝ) ≤ d.right := by exact_mod_cast h.junction_order.le
  obtain ⟨j,hj,hzero⟩ := intermediate_value_Icc ho hc.continuousOn ⟨hl.le,hr.le⟩
  have hleft : (d.left:ℝ) < j := by
    by_contra hh
    have he : j=(d.left:ℝ) := le_antisymm (not_lt.mp hh) hj.1
    rw [he] at hzero
    linarith
  have hright : j < (d.right:ℝ) := by
    by_contra hh
    have he : j=(d.right:ℝ) := le_antisymm hj.2 (not_lt.mp hh)
    rw [he] at hzero
    linarith
  have hrg : (d.right:ℝ) < -(p.g:ℝ) := by exact_mod_cast h.junction_left
  refine ⟨j,⟨hleft,hright⟩,hright.trans hrg,hzero,?_⟩
  have hh : (0:ℝ) < (d.left:ℝ)+((p.g:ℝ)+(1+p.e)/2)/2 := by exact_mod_cast h.height
  simp only [Parameters.charges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Rat.cast_neg,neg_mul,one_mul,neg_neg,zero_mul,add_zero]
  linarith
#print axioms certified_endpoints
#print axioms certified_junction
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple

