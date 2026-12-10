module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsRadicals
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs
open Set Filter Topology Complex Polynomial CoverAux Band SolveAux

 theorem RootOrder.ne {x : ℝ} {rs : List ℝ} {bs : List Bool} (h : RootOrder x rs bs) :
    ∀ r∈rs,x≠r := by
  induction h with
  | nil => simp
  | @cons r b rs bs hr htail ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hr
      · exact ne_of_gt hr
      · exact ne_of_lt hr
    · exact ih q hq

 theorem charge_factor (d : Data) (hA : 0<d.A) (heta : 0<d.η)
    {x : ℝ} {bs : List Bool} (hr : RootOrder x d.roots bs) :
    ∃ m : ℝ,0<m ∧ NumbersAlgebra.PhaseChain.chargeProduct d x=
      m*(d.N.eval x*d.H.eval x*(rootUnit bs).1) := by
  obtain ⟨m,hm,he⟩ := y_positive_unit d hA heta hr
  refine ⟨m,hm,?_⟩
  dsimp only [NumbersAlgebra.PhaseChain.chargeProduct]
  rw [he]
  simp [unitValue,Complex.mul_re,Complex.mul_im]
  ring

private theorem pi_ne_zero_of_order (d : Data) {x : ℝ} {ps : List Bool}
    (hp : d.P.eval x≠0) (hs : RootOrder x [1,d.e] ps) : d.piExtension x (x : ℂ)≠0 := by
  exact d.piExtension_ne_zero x (by rw [eval_real]; exact_mod_cast hp)
    (hs.ne 1 (by simp)) (hs.ne d.e (by simp))

 theorem sine_factor (d : Data) (hA : 0<d.A) (heta : 0<d.η)
    {x : ℝ} {bs ps : List Bool} (hr : RootOrder x d.roots bs)
    (hs : RootOrder x [1,d.e] ps) (hP : d.P.eval x≠0) (hreal : (rootUnit ps).2=0) (k : ℤ) :
    ∃ m : ℝ,0<m ∧ NumbersAlgebra.PhaseChain.algebraicSine d k x=
      m*(((-1 : ℝ)^k)*d.H.eval x*d.P.eval x*(rootUnit bs).2*(rootUnit ps).1) := by
  obtain ⟨ay,hay,hy⟩ := y_positive_unit d hA heta hr
  obtain ⟨ap,hap,hp⟩ := pi_positive_unit d hs
  have hn : 0<Complex.normSq (d.piExtension x (x : ℂ)) :=
    Complex.normSq_pos.mpr (pi_ne_zero_of_order d hP hs)
  refine ⟨ay*ap/Complex.normSq (d.piExtension x (x : ℂ)),div_pos (mul_pos hay hap) hn,?_⟩
  dsimp only [NumbersAlgebra.PhaseChain.algebraicSine]
  rw [Data.phaseExpExtension,Data.z_ofReal,rawLift_projection d heta x,eval_real,Complex.div_im,hy,hp]
  simp only [unitValue,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.ratCast_re,Complex.ratCast_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,
    zero_add,sub_zero,zero_mul,hreal,Rat.cast_zero]
  ring

 theorem parity_factor (d : Data) (heta : 0<d.η) {x : ℝ} {ps : List Bool}
    (hs : RootOrder x [1,d.e] ps) (hP : d.P.eval x≠0)
    (hy : d.yExtension x (rawLift d x : ℂ)=0) (k : ℤ) :
    ∃ m : ℝ,0<m ∧ NumbersAlgebra.PhaseChain.algebraicParity d k x=
      m*(((-1 : ℝ)^k)*d.N.eval x*d.P.eval x*(rootUnit ps).1) := by
  obtain ⟨ap,hap,hp⟩ := pi_positive_unit d hs
  have hn : 0<Complex.normSq (d.piExtension x (x : ℂ)) :=
    Complex.normSq_pos.mpr (pi_ne_zero_of_order d hP hs)
  refine ⟨ap/Complex.normSq (d.piExtension x (x : ℂ)),div_pos hap hn,?_⟩
  dsimp only [NumbersAlgebra.PhaseChain.algebraicParity]
  rw [Data.phaseExpExtension,Data.z_ofReal,rawLift_projection d heta x,eval_real,hy,add_zero,Complex.div_re,hp]
  simp only [unitValue,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.ratCast_re,Complex.ratCast_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,
    zero_add,sub_zero,zero_mul]
  ring
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs.charge_factor
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs.sine_factor
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs.parity_factor
