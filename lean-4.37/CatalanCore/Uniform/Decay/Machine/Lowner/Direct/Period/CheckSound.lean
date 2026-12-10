module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.Check
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.Solution
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box SolveAux SolveAux.Period Set MeasureTheory
open CatalanCore.Uniform.Decay.CurveSign
namespace RowPeriod
set_option maxHeartbeats 1000000
set_option Elab.async false

noncomputable def restore (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension) :=
  fun (x : Fin (r.period.n+1) → ℝ) j => (coordinateExpressions r hd j).eval x
noncomputable def integrand (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension)
    (x : Fin (r.period.n+1) → ℝ) := junctionIntegrand r.format (restore r hd x)

def selection (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension) : Bool :=
  finiteLeafCheck r.format.geometry (.reW r.format.values.J) (imageLo r hd .wide) (imageHi r hd .wide)

abbrev Path (r : CertifiedRowData) :=
  Icc (r.period.algebra.tlo:ℝ) r.period.algebra.thi → (Fin r.period.n → ℝ)

def PathFits (r : CertifiedRowData) (g : Path r) : Prop :=
  Continuous g ∧ (∀ t,InBox r.period.algebra.wide.lo r.period.algebra.wide.hi (g t)) ∧
    ∀ t i,(r.period.equations i).eval (Fin.cons t.val (g t))=0

structure Context (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension) : Prop where
  coordinate : coordinateCheck r hd=true
  equations : Signs.expressionCoverCheck (r.format.geometry.characteristicRows.map (substitute (coordinateExpressions r hd)))
    (List.ofFn r.period.equations)=true
  algebra : r.period.algebra.check r.period.equations=true
  imageAlgebra : r.format.algebraCheck (imageLo r hd .wide) (imageHi r hd .wide)=true
  selection : selection r hd=true

theorem restore_continuous (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension) :
    Continuous (restore r hd) := by
  apply continuous_pi
  intro j
  exact (coordinateExpressions r hd j).contDiff.continuous

theorem image_contains (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension)
    (region : PeriodRegion) {x : Fin (r.period.n+1) → ℝ}
    (hx : InBox (sourceLo r.period region) (sourceHi r.period region) x) :
    InBox (imageLo r hd region) (imageHi r hd region) (restore r hd x) := by
  intro j
  exact ((coordinateExpressions r hd j).enclosure_contains _ _ hx).1

theorem Context.in_box {r : CertifiedRowData} {hd : r.period.dimension=r.format.dimension}
    (ctx : Context r hd) {x : Fin (r.period.n+1) → ℝ}
    (hx : InBox (sourceLo r.period .wide) (sourceHi r.period .wide) x) :
    InBox r.lo r.hi (restore r hd x) := by
  have hb : ∀ j,r.lo j ≤ imageLo r hd .wide j ∧ imageHi r hd .wide j ≤ r.hi j := of_decide_eq_true ctx.coordinate
  intro j
  have he := image_contains r hd .wide hx j
  exact ⟨(Rat.cast_le.mpr (hb j).1).trans he.1,he.2.trans (Rat.cast_le.mpr (hb j).2)⟩

theorem Context.rows_zero {r : CertifiedRowData} {hd : r.period.dimension=r.format.dimension}
    (ctx : Context r hd) (x : Fin (r.period.n+1) → ℝ)
    (he : ∀ i,(r.period.equations i).eval x=0) :
    ∀ e∈r.format.geometry.characteristicRows,e.eval (restore r hd x)=0 := by
  intro e hem
  have hs := Signs.expressionCoverCheck_sound ctx.equations (substitute (coordinateExpressions r hd) e)
    (List.mem_map.mpr ⟨e,hem,rfl⟩)
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hs
  have hz := he i
  rw [hi,substitute_eval] at hz
  exact hz

theorem Context.endpoint_in_box {r : CertifiedRowData} {hd : r.period.dimension=r.format.dimension}
    (ctx : Context r hd) (right : Bool) :
    let t := if right then r.period.algebra.thi else r.period.algebra.tlo
    let box := if right then r.period.algebra.right else r.period.algebra.left
    ∀ y,InBox box.lo box.hi y → InBox r.lo r.hi (restore r hd (Fin.cons (t:ℝ) y))  := by
  dsimp only
  obtain ⟨horder,_,_,_,hl,hr,_⟩ := r.period.algebra.check_spec r.period.equations ctx.algebra
  have ho : (r.period.algebra.tlo:ℝ)≤r.period.algebra.thi := by exact_mod_cast horder
  cases right
  · intro y hy
    exact ctx.in_box (pack_inBox _ _ _ _ ⟨le_rfl,ho⟩
      (r.period.algebra.left.inside_sound r.period.algebra.wide hl hy))
  · intro y hy
    exact ctx.in_box (pack_inBox _ _ _ _ ⟨ho,le_rfl⟩
      (r.period.algebra.right.inside_sound r.period.algebra.wide hr hy))

/-- These are universal producer theorems installed once in the backend.
Only genuine algebraic solution paths are used in dominated convergence. -/
structure ProducerSound (cacheCheck : CertifiedRowData → Bool) (integralTest : IntegralTest) (residualTest : ResidualTest) : Prop where
  measurable : ∀ (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension),
    cacheCheck r=true → r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true → Context r hd →
    ∀ g : Path r,PathFits r g → ∀ t,
      AEStronglyMeasurable (integrand r hd (Fin.cons t.val (g t))) (volume.restrict (Ioo (0:ℝ) 1))
  continuous : ∀ (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension),
    cacheCheck r=true → r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true → Context r hd →
    ∀ g : Path r,PathFits r g → ∀ s∈Ioo (0:ℝ) 1,
      Continuous (fun t => integrand r hd (Fin.cons t.val (g t)) s)
  dominated : ∀ (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension),
    cacheCheck r=true → r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true → Context r hd →
    residualTest r (imageLo r hd .wide) (imageHi r hd .wide) r.period.familyIntegral=true →
    ∀ g : Path r,PathFits r g → ∃ M : ℝ,∀ t s,s∈Ioo (0:ℝ) 1 →
      ‖integrand r hd (Fin.cons t.val (g t)) s‖≤ M
  endpoint : ∀ (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension),
    cacheCheck r=true → r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true → Context r hd →
    ∀ (right : Bool),
    let region := if right then PeriodRegion.right else PeriodRegion.left
    let certificate := if right then r.period.rightIntegral else r.period.leftIntegral
    let target := if right then r.period.algebra.rightValue else r.period.algebra.leftValue
    let t := if right then r.period.algebra.thi else r.period.algebra.tlo
    let box := if right then r.period.algebra.right else r.period.algebra.left
    cacheCheck (endpointRow r hd right)=true →
    integralTest (endpointRow r hd right) (imageLo r hd region) (imageHi r hd region) certificate target=true →
    ∀ y,InBox box.lo box.hi y →
      (∀ i,(r.period.equations i).eval (Fin.cons (t:ℝ) y)=0) → target.Contains
      (junctionIntegral r.format (restore r hd (Fin.cons (t:ℝ) y)))

/-- The actual-context Boolean period checker implies the common exact solution. -/
theorem check_sound (cacheCheck : CertifiedRowData → Bool) (integralTest : IntegralTest) (residualTest : ResidualTest)
    (sound : ProducerSound cacheCheck integralTest residualTest) (r : CertifiedRowData)
    (hcache : cacheCheck r=true)
    (hp : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true)
    (hc : check cacheCheck integralTest residualTest r=true) : ExactSolution r.format r.lo r.hi := by
  by_cases hd : r.period.dimension=r.format.dimension
  · have hs : coordinateCheck r hd=true ∧
        Signs.expressionCoverCheck (r.format.geometry.characteristicRows.map (substitute (coordinateExpressions r hd)))
          (List.ofFn r.period.equations)=true ∧
        r.period.algebra.check r.period.equations=true ∧
        r.format.algebraCheck (imageLo r hd .wide) (imageHi r hd .wide)=true ∧ selection r hd=true ∧
        cacheCheck (endpointRow r hd false)=true ∧ cacheCheck (endpointRow r hd true)=true ∧
        integralTest (endpointRow r hd false) (imageLo r hd .left) (imageHi r hd .left) r.period.leftIntegral r.period.algebra.leftValue=true ∧
        integralTest (endpointRow r hd true) (imageLo r hd .right) (imageHi r hd .right) r.period.rightIntegral r.period.algebra.rightValue=true ∧
        residualTest r (imageLo r hd .wide) (imageHi r hd .wide) r.period.familyIntegral=true := by
      simpa only [check,dif_pos hd,selection,Bool.and_eq_true,and_assoc] using hc
    obtain ⟨hbox,hrows,halg,himage,hselect,hcl,hcr,hl,hr,hfamily⟩ := hs
    have ctx : Context r hd := ⟨hbox,hrows,halg,himage,hselect⟩
    have hcont : ∀ g : Path r,Continuous g →
        (∀ t,InBox r.period.algebra.wide.lo r.period.algebra.wide.hi (g t)) →
        (∀ t i,(r.period.equations i).eval (Fin.cons t.val (g t))=0) →
        Continuous (fun t => junctionIntegral r.format (restore r hd (Fin.cons t.val (g t)))) := by
      intro g hg hb he
      have hfit : PathFits r g := ⟨hg,hb,he⟩
      obtain ⟨M,hM⟩ := sound.dominated r hd hcache hp ctx hfamily g hfit
      let F : Icc (r.period.algebra.tlo:ℝ) r.period.algebra.thi → ℝ → ℂ :=
        fun t s => integrand r hd (Fin.cons t.val (g t)) s
      have hI : Continuous (fun t => ∫ s in Ioo (0:ℝ) 1,F t s) :=
        integral_continuous F M (sound.measurable r hd hcache hp ctx g hfit) hM
          (sound.continuous r hd hcache hp ctx g hfit)
      change Continuous (fun t => (∫ s in Ioo (0:ℝ) 1,F t s).re)
      exact Complex.continuous_re.comp hI
    obtain ⟨g,hg,hgroot,t,hzero⟩ := Direct.check_sound r.period.equations
      (fun x => junctionIntegral r.format (restore r hd x)) r.period.algebra hcont
      (sound.endpoint r hd hcache hp ctx false hcl hl) (sound.endpoint r hd hcache hp ctx true hcr hr) halg
    have hy := (hgroot t).1
    have he := ((hgroot t).2 (g t) hy).mpr rfl
    refine ⟨restore r hd (Fin.cons t.val (g t)),?_,?_,hzero⟩
    · exact ctx.in_box (pack_inBox _ _ _ _ t.property hy)
    · exact ctx.rows_zero _ he
  · simp only [check,dif_neg hd,Bool.false_eq_true] at hc

#print axioms check_sound
end RowPeriod
end CatalanCore.Uniform.Decay.Machine.Direct
