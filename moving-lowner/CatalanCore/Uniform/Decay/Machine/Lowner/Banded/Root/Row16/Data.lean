module
public import CatalanMeasure.CellCert.RawInts
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.GeometryMatch
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhasePlan
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Shapes

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row16
open SolveAux CoverAux Band Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
-- Generated from row16-ivt.json; source SHA256 ee56162cfaba69da268346706914c6cdde95dc6daa43ab0dad84c1ac5af43ff0.
def rationalTape : List ℤ := raw_ints% [15964537,78125,-5,-573639091708896155687252683235996996691205057205240287817817071,542101086242752217003726400434970855712890625,-62,-183619243629804971487739447739406151617142164272916717406850703,108420217248550443400745280086994171142578125,-63,26543722856705064653204805926842479286943351029012165323882621179,2710505431213761085018632002174854278564453125,-64,98506627639711068716131072367378570777394889530529384895913263813,2710505431213761085018632002174854278564453125,-65,-29668421958342697497611405778973615793927373810431092698692813723,2710505431213761085018632002174854278564453125,-65,1092717301809677248112130780948613604609685221339971127822652283,2710505431213761085018632002174854278564453125,-60,-573639091708896155637252683235996996691205057205240287817817071,542101086242752217003726400434970855712890625,-62,-183619243629804971477739447739406151617142164272916717406850703,108420217248550443400745280086994171142578125,-63,98506627639711068718131072367378570777394889530529384895913263813,2710505431213761085018632002174854278564453125,-65,-29668421958342697495611405778973615793927373810431092698692813723,2710505431213761085018632002174854278564453125,-65,1092717301809677248174630780948613604609685221339971127822652283,2710505431213761085018632002174854278564453125,-60,-493856141,208621203,-1,-3481501,167454289,3,132021847,994750041,1,491278829,648150443,0,238167533,959837103,2,-38889847841914880627317985399,931322574615478515625,-29,10000000139,931322574615478515625,-30,-1472640373403595886118810703199,931322574615478515625,-31,1,931322574615478515625,-31,-5837626682975354970452994742229,931322574615478515625,-31,-6061634427572301682313653834037,931322574615478515625,-31,-69557073159659890199976918437,931322574615478515625,-29,-34778536579539525771091289571,931322574615478515625,-28,-27061293690148615342688037923,186264514923095703125,-30,-135306468448269389534135384377,931322574615478515625,-30,-9557700221913178963432642091,931322574615478515625,-29,-9557700220456811281378319029,931322574615478515625,-29,11031166508197267114517350801,7450580596923828125,-30,689447906764893152188996277563,931322574615478515625,-29,719172093149723880981189926683,931322574615478515625,-28,359586046575769839247417743977,931322574615478515625,-27,70727205291520623935783268673,186264514923095703125,-27,1414544105835003935485519158837,931322574615478515625,-29,3598595255390071018803329110327,931322574615478515625,-30,3598595255399126301414271372249,931322574615478515625,-30,1596453675112135476936057644763,931322574615478515625,-29,399113418778913319928683303439,931322574615478515625,-27,1039849973498691629737882761869,931322574615478515625,-29,519924986751104716244414236991,931322574615478515625,-28,4400459075317483358293817230579,931322574615478515625,-30,2200229537663597395891011720863,931322574615478515625,-29,-573613132616745637392768780219,931322574615478515625,-29,-1147226155074348613185988527453,931322574615478515625,-30,1570796062411964631524969577089,931322574615478515625,-29,1570796591177828606919341241009,931322574615478515625,-29,1995044317837169581363583091449,931322574615478515625,-30,1995045273408466119639190186531,931322574615478515625,-30,19764487,78125,-6,1,1953125,-9,-572813931,37252902984619140625,-29,-3580073277,931322574615478515625,-27,3580073277,931322574615478515625,-27,572813931,37252902984619140625,-29]
def rat (i : ℕ) : ℚ := (rationalTape.getD (3*i) 0 : ℚ)/(rationalTape.getD (3*i+1) 1 : ℚ)*(2:ℚ)^(rationalTape.getD (3*i+2) 0)
def geometry : GeometryFormat where
  heads := [(0,1),((-23653/158710),1)]
  e := (1663/1345)
  oldBand := false
  openedProbe := true
  selectedRight := false
  halfOrder := 2
  halfOrder_pos := by decide
  rho := (rat 0)
  enough := by decide +kernel
abbrev n := geometry.unknownCount
instance : NeZero n := ⟨by decide +kernel⟩
def coordinates : CoordinateLayout n where
  oldBand := false
  openedProbe := true
  selectedRight := false
  oldLeft := .param 1
  oldRight := .param 1
  probeLeft := .param 2
  probeRight := .param 3
def family : AlgebraicFamily n where
  coordinates := coordinates
  xi := .param 4
  eta := .param 5
  leading := geometry.A.re
  endpoint := geometry.e
  heads := geometry.heads
  numerator := geometry.N.map ComplexScalar.re
  hRoots := []
def boxLo : Fin n → ℚ := ![(rat 1),(rat 2),(rat 3),(rat 4),(rat 5),(rat 6)]
def boxHi : Fin n → ℚ := ![(rat 7),(rat 8),(rat 3),(rat 9),(rat 10),(rat 11)]
def parameterLo : ℚ := (rat 2)
def parameterHi : ℚ := (rat 8)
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
def cuts : List (Scalar n) := [.param 1,.const (-23653/158710),.const 0,.param 2,.param 3,.const 1,.const (1663/1345)]
def traceSamples : List Signs.TraceSample := [⟨(rat 12),.beforeProbe,[true,true]⟩,⟨(rat 13),.beforeProbe,[true,true]⟩,⟨(-23653/317420),.beforeProbe,[true,true]⟩,⟨(rat 14),.beforeProbe,[true,true]⟩,⟨(rat 15),.probeBand,[false,true]⟩,⟨(rat 16),.afterProbe,[false,false]⟩,⟨(1504/1345),.afterProbe,[false,false]⟩,⟨(3008/1345),.afterProbe,[false,false]⟩]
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
def phaseTaylor : List Row2.Value.Ball := [⟨(rat 17),(rat 18)⟩,⟨(rat 19),(rat 20)⟩,⟨(rat 21),(rat 20)⟩,⟨(rat 22),(rat 20)⟩,⟨-1,0⟩]
def phasePlan : Phase.Plan 5 where
  events := ![.charge 2 true,.charge 4 true,.band (2) false true 2 true 2 2 false false false false,.charge 1 false,.charge 1 false]
  labels := ![-2,0,4,4,3,2]
  baselines := ![1,1,2,2,(3/2),1]
  left := ![true,false,false,false,false,false]
  taylorBoxes := phaseTaylor
theorem phase_plan_check : phasePlan.check=true := by decide +kernel
def leaves : List (ValueLeaf n) := [.V (.param 1),.V (.const (-23653/158710)),.V (.const 0),.V (.param 2),.V (.const 1),.V (.param 3),.V (.const (1663/1345)),.reW (.param 2),.imW (.param 2),.imW (.param 3),.imW (.param 1),.imPhaseInf,.L]
instance : NeZero leaves.length := ⟨by decide +kernel⟩
def valueIntervals : Fin leaves.length → RatInterval := ![⟨(rat 23),(rat 24)⟩,⟨(rat 25),(rat 26)⟩,⟨(rat 27),(rat 28)⟩,⟨(rat 29),(rat 30)⟩,⟨(rat 31),(rat 32)⟩,⟨(rat 33),(rat 34)⟩,⟨(rat 35),(rat 36)⟩,⟨(rat 37),(rat 38)⟩,⟨(rat 39),(rat 40)⟩,⟨(rat 41),(rat 42)⟩,⟨(rat 43),(rat 44)⟩,⟨(rat 45),(rat 46)⟩,⟨(rat 47),(rat 48)⟩]
def values : ValueLayout n where
  leaves := leaves
  J := .param 1
  probeLeft := .param 2
  junctionIm := 10
  probeRe := 7
  levelLeaf := 12
  phaseIm := 11
  junctionIm_query := rfl
  probeRe_query := rfl
  level_query := rfl
  phaseIm_query := rfl
def piInterval : RatInterval := ⟨3141592653589793238/1000000000000000000,3141592653589793239/1000000000000000000⟩
def rate : ℚ := (rat 49)
def rho : ℚ := (rat 0)
def loss : ℚ := (rat 50)
theorem values_check : values.check rho loss boxLo boxHi valueIntervals piInterval=true := by decide +kernel
def periodInterval0 : RatInterval := ⟨(rat 51),(rat 52)⟩
def periodInterval1 : RatInterval := ⟨(rat 53),(rat 54)⟩
/-- The emitter asserts no integral evaluation. These fields are filled
by separately checked value and period certificates. -/
structure IntegralEvidence {D : ClassDRationalDesign} (a : NumbersAlgebra D) (x : Fin n → ℝ)
    (a0 a1 : NumbersAlgebra D) where
  values : ∀ i,(valueIntervals i).Contains (actualValues leaves a x i)
  periodLo : (periodInterval0).Contains (a0.U a0.old.1)
  periodHi : (periodInterval1).Contains (a1.U a1.old.1)
theorem period_lo_check : periodInterval0.strictNegative=true := by decide +kernel
theorem period_hi_check : periodInterval1.strictPositive=true := by decide +kernel
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row16
