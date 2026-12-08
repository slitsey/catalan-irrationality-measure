module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.SheetDisk
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.RealExpressions
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.Sheet
open Complex Set Integrals Numbers.Box SolveAux
 def Side.rationalComponent : Side→(ℚ×ℚ)→ℚ
  | .real,s => s.1
  | .upper,s => s.2
  | .lower,s => -s.2
 theorem Side.rationalComponent_value (side : Side) (s : ℚ×ℚ) :
    (side.rationalComponent s : ℝ)=side.component (Coefficients.normalizer s) := by
  cases side <;> simp [Side.rationalComponent,Side.component,Coefficients.normalizer]
 def Side.check {n : ℕ} (side : Side) (z : ComplexScalar n) (lo hi : Fin n→ℚ) : Bool :=
  match side with
  | .real => true
  | .upper => Signs.scalarCheck .nonnegative z.im lo hi
  | .lower => Signs.scalarCheck .positive (.neg z.im) lo hi
 theorem Side.check_sound {n : ℕ} (side : Side) (z : ComplexScalar n) (lo hi : Fin n→ℚ)
    {x : Fin n→ℝ} (hx : InBox lo hi x) (hc : side.check z lo hi=true) : side.Allows (z.eval x) := by
  cases side
  · trivial
  · have hh := Signs.scalarCheck_sound .nonnegative z.im lo hi hx hc
    simpa only [Side.Allows,Relation.Holds,←scalar_im_value] using hh
  · have hh := Signs.scalarCheck_sound .positive (.neg z.im) lo hi hx hc
    change 0< -z.im.eval x at hh
    change (z.eval x).im<0
    rw [←scalar_im_value]
    linarith
structure RootFactor (n : ℕ) where
  argument : ComplexScalar n
  disk : Disk
  side : Side
 def RootFactor.residual {n : ℕ} (f : RootFactor n) : ComplexScalar n :=
  ComplexScalar.sub f.argument (ComplexScalar.constant
    (f.disk.centre.1^2-f.disk.centre.2^2) (2*f.disk.centre.1*f.disk.centre.2))
 theorem RootFactor.residual_value {n : ℕ} (f : RootFactor n) (x : Fin n→ℝ) :
    f.residual.eval x=f.argument.eval x-(Coefficients.normalizer f.disk.centre)^2 := by
  simp only [RootFactor.residual,ComplexScalar.eval_sub,ComplexScalar.eval_constant,Coefficients.normalizer]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring
 def RootFactor.residualSquare {n : ℕ} (f : RootFactor n) : Scalar n :=
  .add (.mul f.residual.re f.residual.re) (.mul f.residual.im f.residual.im)
 def RootFactor.check {n : ℕ} (f : RootFactor n) (lo hi : Fin n→ℚ) : Bool :=
  decide (0≤f.disk.radius ∧ 0<f.side.rationalComponent f.disk.centre) &&
    f.side.check f.argument lo hi &&
    Signs.scalarCheck .nonnegative
      (.add (.const ((f.side.rationalComponent f.disk.centre*f.disk.radius)^2)) (.neg f.residualSquare)) lo hi
 theorem RootFactor.check_sound {n : ℕ} (f : RootFactor n) (lo hi : Fin n→ℚ)
    {x : Fin n→ℝ} (hx : InBox lo hi x) (hc : f.check lo hi=true) :
    f.disk.Contains (Complex.sqrt (f.argument.eval x)) := by
  have hh : (0≤f.disk.radius ∧ 0<f.side.rationalComponent f.disk.centre) ∧
      f.side.check f.argument lo hi=true ∧
      Signs.scalarCheck .nonnegative
        (.add (.const ((f.side.rationalComponent f.disk.centre*f.disk.radius)^2)) (.neg f.residualSquare)) lo hi=true := by
    simpa only [RootFactor.check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
  obtain ⟨⟨hr,hs⟩,ha,he⟩ := hh
  have hr' : 0<(f.side.rationalComponent f.disk.centre : ℝ) := by exact_mod_cast hs
  have hr0 : 0≤(f.disk.radius : ℝ) := by exact_mod_cast hr
  have hb := Signs.scalarCheck_sound .nonnegative _ lo hi hx he
  change 0≤(((f.side.rationalComponent f.disk.centre*f.disk.radius)^2 : ℚ) : ℝ)-
      (f.residual.re.eval x*f.residual.re.eval x+f.residual.im.eval x*f.residual.im.eval x) at hb
  simp only [scalar_re_value,scalar_im_value,f.residual_value x] at hb
  have heq : ‖f.argument.eval x-(Coefficients.normalizer f.disk.centre)^2‖≤
      (f.side.rationalComponent f.disk.centre : ℝ)*(f.disk.radius : ℝ) := by
    have hn := Complex.normSq_eq_norm_sq (f.argument.eval x-(Coefficients.normalizer f.disk.centre)^2)
    rw [Complex.normSq_apply] at hn
    push_cast at hb
    have hsq : ‖f.argument.eval x-(Coefficients.normalizer f.disk.centre)^2‖^2≤
        ((f.side.rationalComponent f.disk.centre : ℝ)*(f.disk.radius : ℝ))^2 := by
      rw [hn] at hb
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr'.le hr0)).mp hsq
  change ‖Complex.sqrt (f.argument.eval x)-Coefficients.normalizer f.disk.centre‖≤_
  apply sqrt_disk f.side _ _ _ hr0
  · rwa [←Side.rationalComponent_value]
  · exact f.side.check_sound f.argument lo hi hx ha
  · rwa [←Side.rationalComponent_value]
#print axioms RootFactor.check_sound
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.Sheet
