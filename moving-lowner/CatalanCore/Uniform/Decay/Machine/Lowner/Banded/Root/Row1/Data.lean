module
public import CatalanMeasure.CellCert.RawInts
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.GeometryMatch
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhasePlan
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Shapes

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row1
open SolveAux CoverAux Band Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
-- Generated from row1-ivt.json; source SHA256 e691a2e0b343a6a7837e9065c356d2ce3e81a834ecdc5d9442ca15718ded8bf5.
def rationalTape : List ℤ := raw_ints% [-95061115841440827688699311566281,1500000000000000000000000000000000,-8120050486297018841670810119213,20000000000000000000000000000000,-48457719126378453580865246893,312500000000000000000000000000,-96734604117005445602071100841,625000000000000000000000000000,329454427422303222482306261221,390625000000000000000000000000,-31173776303524896951939297384171,100000000000000000000000000000000,21032989750855127743364457663637,50000000000000000000000000000000,-95061115841440827688199311566281,1500000000000000000000000000000000,-8120050486297018841630810119213,20000000000000000000000000000000,-48457719126378453580240246893,312500000000000000000000000000,-96734604117005445600821100841,625000000000000000000000000000,329454427422303222483087511221,390625000000000000000000000000,-31173776303524896951739297384171,100000000000000000000000000000000,21032989750855127743464457663637,50000000000000000000000000000000,-142722547,123562383,-27547730,177819029,-122782423,856690793,32143289,76222817,805962244,874428541,-18463523448776000096067789841,80000000000000000000000000000,4000000079,2000000000000000000000000000000,-756273042560710984817583241003,1000000000000000000000000000000,50000001,50000000000000000000000000000,-6903258131760817307692307692307,2000000000000000000000000000000,1,2000000000000000000000000000000,-2359246537316849816849816849817,400000000000000000000000000000,-8070680708180708180708180708181,2000000000000000000000000000000,-207327201904599710963491196199,1000000000000000000000000000000,-207327201399793184889757325093,1000000000000000000000000000000,-206006248924488282915678705541,1000000000000000000000000000000,-103003124370051078677495022297,500000000000000000000000000000,-45674691462979112033638133351,250000000000000000000000000000,-4567469131943153748591188827,25000000000000000000000000000,-107894319353334949260141911679,1000000000000000000000000000000,-107894319035923827752164031879,1000000000000000000000000000000,3314991046950343737051504492319,1000000000000000000000000000000,828747761775064770841444729751,250000000000000000000000000000,1141056895308438533441233530307,250000000000000000000000000000,182569103257299601970533652173,40000000000000000000000000000,2019433109600873364647502325283,500000000000000000000000000000,4038866488523131451328852337057,1000000000000000000000000000000,-712977922063781933958759356267,500000000000000000000000000000,-712977850053117213687455023757,500000000000000000000000000000,785398051764315636964536825059,250000000000000000000000000000,15707965500611619645088523717,5000000000000000000000000000,147057186505504508918637504213,62500000000000000000000000000,2352915608346910582703573476231,1000000000000000000000000000000,1,1000000,-4510020843,1000000000000000000000000000000,-563748549,125000000000000000000000000000,563748549,125000000000000000000000000000,4510020843,1000000000000000000000000000000]
def rat (i : ℕ) : ℚ := (rationalTape.getD (2*i) 0 : ℚ)/(rationalTape.getD (2*i+1) 1 : ℚ)
def geometry : GeometryFormat where
  heads := [(0,1),((-12/91),1),((-13/180),1)]
  e := (107/80)
  oldBand := true
  openedProbe := false
  selectedRight := false
  halfOrder := 2
  halfOrder_pos := by decide
  rho := (40389/5000)
  enough := by decide +kernel
abbrev n := geometry.unknownCount
instance : NeZero n := ⟨by decide +kernel⟩
def coordinates : CoordinateLayout n where
  oldBand := true
  openedProbe := false
  selectedRight := false
  oldLeft := .param 2
  oldRight := .param 3
  probeLeft := .param 4
  probeRight := .param 4
def family : AlgebraicFamily n where
  coordinates := coordinates
  xi := .param 5
  eta := .param 6
  leading := geometry.A.re
  endpoint := geometry.e
  heads := geometry.heads
  numerator := geometry.N.map ComplexScalar.re
  hRoots := [.param 4]
def boxLo : Fin n → ℚ := ![(rat 0),(rat 1),(rat 2),(rat 3),(rat 4),(rat 5),(rat 6)]
def boxHi : Fin n → ℚ := ![(rat 7),(rat 8),(rat 9),(rat 10),(rat 11),(rat 12),(rat 13)]
def parameterLo : ℚ := (rat 0)
def parameterHi : ℚ := (rat 7)
theorem coordinate_check : coordinates.check boxLo boxHi=true := by decide +kernel
theorem degree_check : family.degreeCheck=true := by decide +kernel
theorem top_match : geometry.topMatch=true := by decide +kernel

theorem algebra_guard_0 : (family.basicGuards.get ⟨0,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_1 : (family.basicGuards.get ⟨1,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_2 : (family.basicGuards.get ⟨2,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_3 : (family.basicGuards.get ⟨3,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_4 : (family.basicGuards.get ⟨4,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_5 : (family.basicGuards.get ⟨5,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_6 : (family.basicGuards.get ⟨6,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_7 : (family.basicGuards.get ⟨7,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_8 : (family.basicGuards.get ⟨8,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_9 : (family.basicGuards.get ⟨9,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_10 : (family.basicGuards.get ⟨10,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_11 : (family.basicGuards.get ⟨11,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_12 : (family.basicGuards.get ⟨12,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_13 : (family.basicGuards.get ⟨13,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_14 : (family.basicGuards.get ⟨14,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_15 : (family.basicGuards.get ⟨15,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_16 : (family.basicGuards.get ⟨16,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_17 : (family.basicGuards.get ⟨17,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_18 : (family.basicGuards.get ⟨18,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
def cuts : List (Scalar n) := [.param 2,.param 3,.const (-12/91),.const (-13/180),.const 0,.param 4,.const 1,.const (107/80)]
def traceSamples : List Signs.TraceSample := [⟨(rat 14),.beforeProbe,[true,true]⟩,⟨(rat 15),.oldBand,[false,true]⟩,⟨(rat 16),.beforeProbe,[false,false]⟩,⟨(-3343/32760),.beforeProbe,[false,false]⟩,⟨(-13/360),.beforeProbe,[false,false]⟩,⟨(rat 17),.beforeProbe,[false,false]⟩,⟨(rat 18),.afterProbe,[false,false]⟩,⟨(187/160),.afterProbe,[false,false]⟩,⟨(187/80),.afterProbe,[false,false]⟩]
def traceTable : Signs.TraceTable n := ⟨cuts,traceSamples⟩
theorem trace_manifest_check : Signs.expressionCoverCheck (Signs.criticalExpressions family) cuts=true := by decide +kernel
theorem trace_chain_check : Signs.sampleChainCheck cuts (traceSamples.map Signs.TraceSample.expression) boxLo boxHi=true := by decide +kernel
theorem trace_sample_0 : Signs.sampleCheck family (traceSamples.get ⟨0,by decide +kernel⟩) boxLo boxHi=true := by decide +kernel
theorem trace_sample_1 : Signs.sampleCheck family (traceSamples.get ⟨1,by decide +kernel⟩) boxLo boxHi=true := by decide +kernel
theorem trace_sample_2 : Signs.sampleCheck family (traceSamples.get ⟨2,by decide +kernel⟩) boxLo boxHi=true := by decide +kernel
theorem trace_sample_3 : Signs.sampleCheck family (traceSamples.get ⟨3,by decide +kernel⟩) boxLo boxHi=true := by decide +kernel
theorem trace_sample_4 : Signs.sampleCheck family (traceSamples.get ⟨4,by decide +kernel⟩) boxLo boxHi=true := by decide +kernel
theorem trace_sample_5 : Signs.sampleCheck family (traceSamples.get ⟨5,by decide +kernel⟩) boxLo boxHi=true := by decide +kernel
theorem trace_sample_6 : Signs.sampleCheck family (traceSamples.get ⟨6,by decide +kernel⟩) boxLo boxHi=true := by decide +kernel
theorem trace_sample_7 : Signs.sampleCheck family (traceSamples.get ⟨7,by decide +kernel⟩) boxLo boxHi=true := by decide +kernel
theorem trace_sample_8 : Signs.sampleCheck family (traceSamples.get ⟨8,by decide +kernel⟩) boxLo boxHi=true := by decide +kernel
def phaseTaylor : List Row2.Value.Ball := [⟨(rat 19),(rat 20)⟩,⟨(rat 21),(rat 22)⟩,⟨(rat 23),(rat 24)⟩,⟨(rat 25),(rat 24)⟩,⟨(rat 26),(rat 24)⟩,⟨-1,0⟩]
def phasePlan : Phase.Plan 6 where
  events := ![.band (-1) false false 1 true 1 1 false false true false,.charge 2 true,.charge 2 true,.charge 4 true,.charge 1 false,.charge 1 false]
  labels := ![-2,-4,-2,0,4,3,2]
  baselines := ![1,1,1,1,2,(3/2),1]
  left := ![true,false,false,false,false,false,false]
  taylorBoxes := phaseTaylor
theorem phase_plan_check : phasePlan.check=true := by decide +kernel
def leaves : List (ValueLeaf n) := [.V (.param 2),.V (.const (-12/91)),.V (.const (-13/180)),.V (.const 0),.V (.const 1),.V (.const (107/80)),.reW (.param 4),.imW (.param 2),.imPhaseInf,.L]
instance : NeZero leaves.length := ⟨by decide +kernel⟩
def valueIntervals : Fin leaves.length → RatInterval := ![⟨(-41465446041/200000000000),(-207327173099/1000000000000)⟩,⟨(-51501569703/250000000000),(-206006218853/1000000000000)⟩,⟨(-182698796639/1000000000000),(-18269873449/100000000000)⟩,⟨(-2697358757/25000000000),(-107894288109/1000000000000)⟩,⟨(1657495321933/500000000000),(662998290037/200000000000)⟩,⟨(4564226597639/1000000000000),(4564228565027/1000000000000)⟩,⟨(4038863262243/1000000000000),(2019434722741/500000000000)⟩,⟨(-1425958761181/1000000000000),(-1425952783053/1000000000000)⟩,⟨(785324361199/250000000000),(196367991399/62500000000)⟩,⟨(470521541609/200000000000),(235322288439/100000000000)⟩]
def values : ValueLayout n where
  leaves := leaves
  J := .param 2
  probeLeft := .param 4
  junctionIm := 7
  probeRe := 6
  levelLeaf := 9
  phaseIm := 8
  junctionIm_query := rfl
  probeRe_query := rfl
  level_query := rfl
  phaseIm_query := rfl
def piInterval : RatInterval := ⟨3141592653589793238/1000000000000000000,3141592653589793239/1000000000000000000⟩
def rate : ℚ := (433677/100000)
def rho : ℚ := (40389/5000)
def loss : ℚ := (rat 47)
theorem values_check : values.check rho loss boxLo boxHi valueIntervals piInterval=true := by decide +kernel
def periodInterval0 : RatInterval := ⟨(rat 48),(rat 49)⟩
def periodInterval1 : RatInterval := ⟨(rat 50),(rat 51)⟩
/-- The emitter asserts no integral evaluation. These fields are filled
by separately checked value and period certificates. -/
structure IntegralEvidence (a : NumbersAlgebra Rows.row1Design) (x : Fin n → ℝ)
    (a0 a1 : NumbersAlgebra Rows.row1Design) where
  values : ∀ i,(valueIntervals i).Contains (actualValues leaves a x i)
  periodLo : (periodInterval0).Contains (a0.U a0.old.1)
  periodHi : (periodInterval1).Contains (a1.U a1.old.1)
theorem period_lo_check : periodInterval0.strictNegative=true := by decide +kernel
theorem period_hi_check : periodInterval1.strictPositive=true := by decide +kernel
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row1
