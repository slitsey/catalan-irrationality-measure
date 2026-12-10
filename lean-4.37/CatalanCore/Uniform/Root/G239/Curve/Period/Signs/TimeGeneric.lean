module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.TimeOperations
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.PhysicalSource
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
noncomputable def physicalTimeNormalized (P : Parameters) : NormalizedData (ℝ → ℂ) :=
  ⟨fun _ => AlgebraicData.a1 P,fun _ => AlgebraicData.a2 P,fun _ => AlgebraicData.a3 P,
    fun _ => AlgebraicData.b1 P,fun _ => AlgebraicData.b2 P⟩


theorem time_scalar_rel (bases : Powers) (s : ℝ) :
    (timeOperations bases).Relates (scalarOperations bases ((s : ℂ)-1/2))
      (fun f z => f s = z) where
  constant := by intros; rfl
  add := fun hf hg => congrArg₂ (·+·) hf hg
  neg := fun hf => congrArg Neg.neg hf
  mul := fun hf hg => congrArg₂ (·*·) hf hg
  coordinate := rfl
  normalize := fun hf => hf


def trivialOperations : Operations _root_.Unit where
  constant := fun _ _ => ()
  add := fun _ _ => ()
  neg := fun _ => ()
  mul := fun _ _ => ()
  coordinate := ()
  normalize := id

theorem time_continuous_rel (bases : Powers) :
    (timeOperations bases).Relates trivialOperations (fun f _ => Continuous f) where
  constant := by intros; exact continuous_const
  add := fun hf hg => hf.add hg
  neg := fun hf => hf.neg
  mul := fun hf hg => hf.mul hg
  coordinate := by unfold timeOperations; fun_prop
  normalize := fun hf => hf


noncomputable def quadraticPath (m l b : ℂ) (s : ℝ) : ℂ :=
  m+l*(2*((s:ℂ)-1/2))+b*(1-(2*((s:ℂ)-1/2))^2)

theorem quadraticPath_continuous (m l b : ℂ) : Continuous (quadraticPath m l b) := by
  unfold quadraticPath; fun_prop

noncomputable def timeQuantitiesForPath (bases : Powers) {P : Parameters}
    (d : AlgebraicData P) (m l b : ℂ) (U J : ℝ → ℂ) : RootQuantities (ℝ → ℂ) :=
  programRootQuantities (timeOperations bases) (physicalTimeNormalized P)
    (fun i _ => (d.v i:ℂ)) (fun _ => m) (fun _ => l) (fun _ => b) U J

theorem timeQuantitiesForPath_taylor (bases : Powers) (ha : bases.a=2)
    {P : Parameters} (d : AlgebraicData P) (m l b : ℂ) (U J : ℝ → ℂ) (s : ℝ) (h : ℂ) :
    let q := timeQuantitiesForPath bases d m l b U J
    q.residual s+(1-q.inverseDefect s)*h+q.quadratic s*h^2+q.cubic s*h^3+q.quartic s*h^4=
      J s*d.G (U s+h) (quadraticPath m l b s) := by
  let q := timeQuantitiesForPath bases d m l b U J
  let q' := programRootQuantities (scalarOperations bases ((s:ℂ)-1/2))
    (physicalNormalized P) (fun i => (d.v i:ℂ)) m l b (U s) (J s)
  have hr := programRootQuantities_rel (time_scalar_rel bases s)
    (d := physicalTimeNormalized P) (e := physicalNormalized P)
    (coords := fun i _ => (d.v i:ℂ)) (vals := fun i => (d.v i:ℂ))
    (m := fun _ => m) (l := fun _ => l) (b := fun _ => b) (U := U) (J := J)
    rfl rfl rfl rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl
  change q.residual s=q'.residual ∧ q.inverseDefect s=q'.inverseDefect ∧
    q.quadratic s=q'.quadratic ∧ q.cubic s=q'.cubic ∧ q.quartic s=q'.quartic at hr
  have ht := programRootQuantities_taylor bases ha d ((s:ℂ)-1/2) m l b (U s) (J s) h
  change q'.residual+(1-q'.inverseDefect)*h+q'.quadratic*h^2+q'.cubic*h^3+q'.quartic*h^4=_ at ht
  rw [← hr.1,← hr.2.1,← hr.2.2.1,← hr.2.2.2.1,← hr.2.2.2.2] at ht
  exact ht

theorem timeQuantitiesForPath_continuous (bases : Powers) {P : Parameters}
    (d : AlgebraicData P) (m l b : ℂ) (U J : ℝ → ℂ) (hU : Continuous U) (hJ : Continuous J) :
    let q := timeQuantitiesForPath bases d m l b U J
    Continuous q.residual ∧ Continuous q.inverseDefect ∧ Continuous q.quadratic ∧
      Continuous q.cubic ∧ Continuous q.quartic := by
  exact programRootQuantities_rel (time_continuous_rel bases)
    (d := physicalTimeNormalized P) (e := ⟨(),(),(),(),()⟩)
    (m' := ()) (l' := ()) (b' := ()) (U' := ()) (J' := ())
    (coords := fun i _ => (d.v i:ℂ)) (vals := fun _ => ())
    (m := fun _ => m) (l := fun _ => l) (b := fun _ => b) (U := U) (J := J)
    continuous_const continuous_const continuous_const continuous_const continuous_const
    (fun _ => continuous_const) continuous_const continuous_const continuous_const hU hJ

theorem path_inverse_nonzero_of_defect (bases : Powers) {P : Parameters} (d : AlgebraicData P)
    (m l b : ℂ) (U J : ℝ → ℂ) (s : ℝ)
    (h : ‖(timeQuantitiesForPath bases d m l b U J).inverseDefect s‖≤1/1000) : J s≠0 := by
  intro hz
  have he : (timeQuantitiesForPath bases d m l b U J).inverseDefect s=1 := by
    simp only [timeQuantitiesForPath,programRootQuantities,timeOperations,hz,zero_mul,neg_zero,add_zero]
    norm_num [Operations.integer,timeOperations,Powers.value,GaussianInt.toComplex_def']
  rw [he] at h
  norm_num at h
#print axioms timeQuantitiesForPath_taylor
#print axioms timeQuantitiesForPath_continuous
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
