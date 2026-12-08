module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsChecks
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs
open Set Filter Topology Complex Polynomial CoverAux Band SolveAux
open CatalanCore.Uniform.Decay.CurveSign

 theorem y_zero_of_root (d : Data) (heta : 0<d.η) {x : ℝ} (hx : x∈d.roots) :
    d.yExtension x (rawLift d x : ℂ)=0 := by
  have hz : d.rootsExtension x (x : ℂ)=0 := by
    unfold Data.rootsExtension
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨x,hx,by simp [realRadicalExtension]⟩
  rw [Data.yExtension,Data.z_ofReal,rawLift_projection d heta x,hz,mul_zero]

 theorem phase_im_zero_of_root (d : Data) (heta : 0<d.η) {x : ℝ} {ps : List Bool}
    (hx : x∈d.roots) (hs : RootOrder x [1,d.e] ps) (hu : (rootUnit ps).2=0) :
    (d.phaseExpExtension x (rawLift d x : ℂ)).im=0 := by
  obtain ⟨m,hm,he⟩ := pi_positive_unit d hs
  rw [Data.phaseExpExtension,Data.z_ofReal,rawLift_projection d heta x,eval_real,
    y_zero_of_root d heta hx,add_zero,Complex.div_im,he]
  simp [unitValue,Complex.mul_re,Complex.mul_im,hu]

 def parityCheck {n : ℕ} (f : AlgebraicFamily n) (t : Scalar n) (ps : List Bool) (k : ℤ)
    (positive : Bool) (lo hi : Fin n→ℚ) : Bool :=
  rootCheck t [.const 1,.const f.endpoint] ps lo hi && decide ((rootUnit ps).2=0) &&
    scalarCheck .nonzero (pExpression f t) lo hi &&
    scalarCheck (signRelation positive) (parityExpression f t ps k) lo hi
 theorem parityCheck_sound {n : ℕ} (f : AlgebraicFamily n) (t : Scalar n) (ps : List Bool) (k : ℤ)
    (positive : Bool) (lo hi : Fin n→ℚ) {x : Fin n→ℝ} (hx : InBox lo hi x)
    (ha : (f.data x).Admissible) (hr : t.eval x∈(f.data x).roots)
    (hc : parityCheck f t ps k positive lo hi=true) :
    ((f.data x).phaseExpExtension (t.eval x) (rawLift (f.data x) (t.eval x) : ℂ)).im=0 ∧
      SignHolds positive (NumbersAlgebra.PhaseChain.algebraicParity (f.data x) k (t.eval x)) := by
  have hh : ((rootCheck t [.const 1,.const f.endpoint] ps lo hi=true ∧ decide ((rootUnit ps).2=0)=true) ∧
      scalarCheck .nonzero (pExpression f t) lo hi=true) ∧
      scalarCheck (signRelation positive) (parityExpression f t ps k) lo hi=true := by
    simpa only [parityCheck,Bool.and_eq_true] using hc
  have hs : RootOrder (t.eval x) [1,(f.data x).e] ps := by
    simpa only [List.map_cons,List.map_nil,Scalar.eval,Expr.value,Rat.cast_one,AlgebraicFamily.data] using
      rootCheck_sound t [.const 1,.const f.endpoint] ps lo hi hx hh.1.1.1
  have hP := scalarCheck_sound .nonzero (pExpression f t) lo hi hx hh.1.2
  rw [pExpression_value] at hP
  refine ⟨phase_im_zero_of_root (f.data x) ha.η_pos hr hs (of_decide_eq_true hh.1.1.2),?_⟩
  obtain ⟨m,hm,he⟩ := parity_factor (f.data x) ha.η_pos hs hP (y_zero_of_root (f.data x) ha.η_pos hr) k
  apply sign_of_positive_factor hm he positive
  have hsig := scalarCheck_sound (signRelation positive) (parityExpression f t ps k) lo hi hx hh.2
  rw [parityExpression_value] at hsig
  exact (signRelation_holds positive _).mp hsig
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs.parityCheck_sound
