module
public import CatalanMeasure.CellCert.RawInts
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.GeometryMatch
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhasePlan
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards
public import CatalanCore.Uniform.Content.Shape.Alt

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row19
open SolveAux CoverAux Band Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
-- Generated from row19-ivt.json; source SHA256 7db8546fafe395399556b3d6352d9d60d096ac1461242de5f3294cdeb8099d75.
def rationalTape : List ℤ := raw_ints% [-3467728437135399160157094999585338818825880740132214357,1387778780781445675529539585113525390625,-56,-2783003073625940874871308357205140755157696331817149991,277555756156289135105907917022705078125,-55,-1244237124615457439596503891135111586380332795632141151,277555756156289135105907917022705078125,-55,-1239595426295627914440963472975200048871068388264626787,277555756156289135105907917022705078125,-55,7915979955783086671676579000110700221430323776971956057,277555756156289135105907917022705078125,-55,-2736239722638135778388638259405386760688200205842682781,277555756156289135105907917022705078125,-55,3826234839535883711977267623346453700990331648560102371,277555756156289135105907917022705078125,-55,-3467728437135399159957094999585338818825880740132214357,1387778780781445675529539585113525390625,-56,-2783003073625940874671308357205140755157696331817149991,277555756156289135105907917022705078125,-55,-1244237124615457439396503891135111586380332795632141151,277555756156289135105907917022705078125,-55,-1239595426295627914240963472975200048871068388264626787,277555756156289135105907917022705078125,-55,7915979955783086671876579000110700221430323776971956057,277555756156289135105907917022705078125,-55,-2736239722638135778188638259405386760688200205842682781,277555756156289135105907917022705078125,-55,3826234839535883712177267623346453700990331648560102371,277555756156289135105907917022705078125,-55,-72369635,32180767,-1,-18784931,37814407,-2,-76364311,222165285,-2,111499581,70426897,-2,252353375,70426897,-2,-467265623781351144271235302141,931322574615478515625,-31,40000000651,931322574615478515625,-31,-1128753939884446649698237047407,931322574615478515625,-30,10000000151,931322574615478515625,-30,-8035308358847644092932139235459,931322574615478515625,-31,1,931322574615478515625,-31,-12333136683817992757000968123633,931322574615478515625,-31,-8157425149700598802395209580839,931322574615478515625,-31,-21676847527041578630906687889,931322574615478515625,-27,-173414780211658937271430160791,931322574615478515625,-30,-30752468525599531802791644299,186264514923095703125,-30,-76881171312441565922081559811,931322574615478515625,-29,-105004821491308124451119288389,931322574615478515625,-30,-105004821488515462445790492523,931322574615478515625,-30,12191038622351143040611675293,7450580596923828125,-29,761939913898073689536195211599,931322574615478515625,-28,1741941608064126963483211632193,931322574615478515625,-29,174194160806726667832296666601,186264514923095703125,-28,3691265081633732262140009663207,931322574615478515625,-30,1845632591598188050397124181517,931322574615478515625,-29,-328168744387731269228637010501,931322574615478515625,-28,-262534976692379385629914301983,186264514923095703125,-30,3141592106965636909145209705963,931322574615478515625,-30,3141593200213949567736418071143,931322574615478515625,-30,66504392371810775272514043471,931322574615478515625,-25,425628310691997977355533167341,186264514923095703125,-30,1829349,15625,-5,1,390625,-8,-36648305691,931322574615478515625,-30,-36648042553,931322574615478515625,-30,36648042553,931322574615478515625,-30,36648305691,931322574615478515625,-30]
def rat (i : ℕ) : ℚ := (rationalTape.getD (3*i) 0 : ℚ)/(rationalTape.getD (3*i+1) 1 : ℚ)*(2:ℚ)^(rationalTape.getD (3*i+2) 0)
def geometry : GeometryFormat where
  heads := [((-8/167),3)]
  e := (113/100)
  oldBand := true
  openedProbe := false
  selectedRight := false
  halfOrder := 2
  halfOrder_pos := by decide
  rho := (369127/50000)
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
def cuts : List (Scalar n) := [.param 2,.param 3,.const (-8/167),.const 0,.param 4,.const 1,.const (113/100)]
def traceSamples : List Signs.TraceSample := [⟨(rat 14),.beforeProbe,[true,true]⟩,⟨(rat 15),.oldBand,[false,true]⟩,⟨(rat 16),.beforeProbe,[false,false]⟩,⟨(-4/167),.beforeProbe,[false,false]⟩,⟨(rat 17),.beforeProbe,[false,false]⟩,⟨(rat 18),.afterProbe,[false,false]⟩,⟨(213/200),.afterProbe,[false,false]⟩,⟨(213/100),.afterProbe,[false,false]⟩]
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
def phaseTaylor : List Row2.Value.Ball := [⟨(rat 19),(rat 20)⟩,⟨(rat 21),(rat 22)⟩,⟨(rat 23),(rat 24)⟩,⟨(rat 25),(rat 24)⟩,⟨(rat 26),(rat 24)⟩,⟨-1,0⟩]
def phasePlan : Phase.Plan 5 where
  events := ![.band (-1) false false 1 true 1 1 false false true false,.charge 6 true,.charge 2 true,.charge 1 false,.charge 1 false]
  labels := ![-2,-4,2,4,3,2]
  baselines := ![1,1,1,2,(3/2),1]
  left := ![true,false,false,false,false,false]
  taylorBoxes := phaseTaylor
theorem phase_plan_check : phasePlan.check=true := by decide +kernel
def leaves : List (ValueLeaf n) := [.V (.param 2),.V (.const (-8/167)),.V (.const 0),.V (.const 1),.V (.const (113/100)),.reW (.param 4),.imW (.param 2),.imPhaseInf,.L]
instance : NeZero leaves.length := ⟨by decide +kernel⟩
def valueIntervals : Fin leaves.length → RatInterval := ![⟨(rat 27),(rat 28)⟩,⟨(rat 29),(rat 30)⟩,⟨(rat 31),(rat 32)⟩,⟨(rat 33),(rat 34)⟩,⟨(rat 35),(rat 36)⟩,⟨(rat 37),(rat 38)⟩,⟨(rat 39),(rat 40)⟩,⟨(rat 41),(rat 42)⟩,⟨(rat 43),(rat 44)⟩]
def values : ValueLayout n where
  leaves := leaves
  J := .param 2
  probeLeft := .param 4
  junctionIm := 6
  probeRe := 5
  levelLeaf := 8
  phaseIm := 7
  junctionIm_query := rfl
  probeRe_query := rfl
  level_query := rfl
  phaseIm_query := rfl
def piInterval : RatInterval := ⟨3141592653589793238/1000000000000000000,3141592653589793239/1000000000000000000⟩
def rate : ℚ := (rat 45)
def rho : ℚ := (369127/50000)
def loss : ℚ := (rat 46)
theorem values_check : values.check rho loss boxLo boxHi valueIntervals piInterval=true := by decide +kernel
def periodInterval0 : RatInterval := ⟨(rat 47),(rat 48)⟩
def periodInterval1 : RatInterval := ⟨(rat 49),(rat 50)⟩
/-- The emitter asserts no integral evaluation. These fields are filled
by separately checked value and period certificates. -/
structure IntegralEvidence {D : ClassDRationalDesign} (a : NumbersAlgebra D) (x : Fin n → ℝ)
    (a0 a1 : NumbersAlgebra D) where
  values : ∀ i,(valueIntervals i).Contains (actualValues leaves a x i)
  periodLo : (periodInterval0).Contains (a0.U a0.old.1)
  periodHi : (periodInterval1).Contains (a1.U a1.old.1)
theorem period_lo_check : periodInterval0.strictNegative=true := by decide +kernel
theorem period_hi_check : periodInterval1.strictPositive=true := by decide +kernel
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row19
