module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsEndpoint
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseWalk

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase

open Complex Set Filter Topology Polynomial CoverAux Band SolveAux
open NumbersAlgebra.PhaseChain
open CatalanCore.Uniform.Decay.CurveSign

theorem endpoint_y_zero (d : Data) (heta : 0<d.η) {x : ℝ} (hx : x∈d.roots) :
    d.yExtension x (rawLift d x)=0 := by
  have hz : d.rootsExtension x (x : ℂ)=0 := by
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨x,hx,by simp [realRadicalExtension]⟩
  rw [Data.yExtension,Data.z_ofReal,rawLift_projection d heta x,hz,mul_zero]

theorem endpoint_exponential_im_zero (d : Data) (heta : 0<d.η) {x : ℝ}
    (hx : x∈d.roots) {ps : List Bool} (hs : Signs.RootOrder x [1,d.e] ps)
    (hreal : (Signs.rootUnit ps).2=0) : (d.phaseExpExtension x (rawLift d x)).im=0 := by
  obtain ⟨m,hm,hp⟩ := Signs.pi_positive_unit d hs
  have hpim : (d.piExtension x (x : ℂ)).im=0 := by
    rw [hp]
    simp [Signs.unitValue,hreal]
  rw [Data.phaseExpExtension,Data.z_ofReal,rawLift_projection d heta x,endpoint_y_zero d heta hx,
    add_zero,eval_real,Complex.div_im]
  simp [hpim]

def parityCheck {v : ℕ} (f : AlgebraicFamily v) (t : Scalar v) (ps : List Bool)
    (k : ℤ) (positive : Bool) (lo hi : Fin v→ℚ) : Bool :=
  Signs.rootCheck t [.const 1,.const f.endpoint] ps lo hi &&
    Signs.scalarCheck .nonzero (Signs.pExpression f t) lo hi &&
    Signs.scalarCheck (Signs.signRelation positive) (Signs.parityExpression f t ps k) lo hi

theorem parityCheck_sound {v : ℕ} (f : AlgebraicFamily v) (t : Scalar v) (ps : List Bool)
    (k : ℤ) (positive : Bool) (lo hi : Fin v→ℚ) {x : Fin v→ℝ} (hx : InBox lo hi x)
    (ha : (f.data x).Admissible) (hend : t.eval x∈(f.data x).roots)
    (hc : parityCheck f t ps k positive lo hi=true) :
    Signs.SignHolds positive (algebraicParity (f.data x) k (t.eval x)) := by
  have hh : (Signs.rootCheck t [.const 1,.const f.endpoint] ps lo hi=true ∧
      Signs.scalarCheck .nonzero (Signs.pExpression f t) lo hi=true) ∧
      Signs.scalarCheck (Signs.signRelation positive) (Signs.parityExpression f t ps k) lo hi=true := by
    simpa only [parityCheck,Bool.and_eq_true] using hc
  have hs : Signs.RootOrder (t.eval x) [1,(f.data x).e] ps :=
    by simpa [AlgebraicFamily.data,Scalar.eval,Expr.value] using
      Signs.rootCheck_sound t [.const 1,.const f.endpoint] ps lo hi hx hh.1.1
  have hP := Signs.scalarCheck_sound .nonzero (Signs.pExpression f t) lo hi hx hh.1.2
  rw [Signs.pExpression_value] at hP
  obtain ⟨m,hm,he⟩ := Signs.parity_factor (f.data x) ha.η_pos hs hP
    (endpoint_y_zero (f.data x) ha.η_pos hend) k
  apply Signs.sign_of_positive_factor hm he positive
  have hv := Signs.scalarCheck_sound (Signs.signRelation positive) (Signs.parityExpression f t ps k)
    lo hi hx hh.2
  rw [Signs.parityExpression_value] at hv
  exact (Signs.signRelation_holds positive _).mp hv

#print axioms endpoint_y_zero
#print axioms endpoint_exponential_im_zero
#print axioms parityCheck_sound

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
