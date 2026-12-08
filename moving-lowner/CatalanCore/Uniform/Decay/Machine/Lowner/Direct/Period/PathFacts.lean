module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.CheckSound
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.ModelContinuity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Regular
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteFactorySound
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowPeriod
open Lowner Lowner.Numbers.Box SolveAux SolveAux.Period Set MeasureTheory
open CatalanCore.Uniform.Decay.CurveSign
set_option maxHeartbeats 1000000
set_option Elab.async false

noncomputable def pathCoordinates (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension)
    (g : Path r) (t : Icc (r.period.algebra.tlo:ℝ) r.period.algebra.thi) :=
  restore r hd (Fin.cons t.val (g t))

theorem pathCoordinates_continuous (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension)
    (g : Path r) (hg : PathFits r g) : Continuous (pathCoordinates r hd g) := by
  apply (restore_continuous r hd).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_subtype_val
  · exact (continuous_apply j).comp hg.1

theorem path_measurable (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension)
    (hp : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true) (ctx : Context r hd)
    (g : Path r) (hg : PathFits r g) (t : Icc (r.period.algebra.tlo:ℝ) r.period.algebra.thi) :
    AEStronglyMeasurable (integrand r hd (Fin.cons t.val (g t))) (volume.restrict (Ioo (0:ℝ) 1)) := by
  have hx := image_contains r hd .wide (pack_inBox _ _ _ _ t.property (hg.2.1 t))
  have hr := ctx.rows_zero _ (hg.2.2 t)
  let a := r.format.algebra _ _ _ hx hr ctx.imageAlgebra
  have hreg := finite_regular a (r.format.values.J.eval (pathCoordinates r hd g t)) 1 1
  have hc := hreg.numerator.div (hreg.denominator.mul hreg.radical) hreg.nonzero
  have hsubset : Ioo (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 := fun _ h => ⟨h.1.le,h.2.le⟩
  exact (hc.mono hsubset).aestronglyMeasurable measurableSet_Ioo

theorem path_pointwise_continuous (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension)
    (hp : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true) (ctx : Context r hd)
    (hh : ∀ p∈r.format.geometry.heads,0<p.2)
    (g : Path r) (hg : PathFits r g) (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
    Continuous (fun t => integrand r hd (Fin.cons t.val (g t)) s) := by
  let X := pathCoordinates r hd g
  have hX : Continuous X := pathCoordinates_continuous r hd g hg
  have hx := fun t => image_contains r hd .wide (pack_inBox _ _ _ _ t.property (hg.2.1 t))
  have hr := fun t => ctx.rows_zero _ (hg.2.2 t)
  let a := fun t => r.format.algebra _ _ (X t) (hx t) (hr t) ctx.imageAlgebra
  have he := fun t => finiteModel_equivalent r.format r.format.values.J _ _ (X t)
    (hx t) (hr t) ctx.imageAlgebra hh ctx.selection
  have hη : ∀ t,0<X t r.format.geometry.etaIndex := by
    intro t
    change 0<(FiniteFactory.model r.format.geometry r.format.values.J (X t)).η
    rw [(he t).eta]
    exact ((a t).factors_valid _).eta_pos
  have hA : ∀ t,0<r.format.geometry.A.re.eval (X t) := by
    intro t
    change 0<(FiniteFactory.model r.format.geometry r.format.values.J (X t)).A
    rw [(he t).amplitude]
    exact ((a t).factors_valid _).A_pos
  have hk := fun t => r.format.kernel_polynomial _ _ (X t) (hx t) (hr t) ctx.imageAlgebra hh
  have hn := fun t => (finite_regular (a t) (r.format.values.J.eval (X t)) 1 1).nonzero s ⟨hs.1.le,hs.2.le⟩
  exact actual_finite_integrand_continuous r.format.geometry r.format.values.J X hX
    (fun t => r.format.family.data (X t)) hη hA he hk 1 1 hs hn


#print axioms path_measurable
#print axioms path_pointwise_continuous
end CatalanCore.Uniform.Decay.Machine.Direct.RowPeriod
