module
public import CatalanMeasure.CellCert.RawInts
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.GeometryMatch
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhasePlan
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Shapes

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row17
open SolveAux CoverAux Band Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
-- Generated from row17-ivt.json; source SHA256 d6bd2fb44358f245fe7ae7c346293b042d85e561349b273281f27c74a98ceb5e.
def rationalTape : List ℤ := raw_ints% [13253833,15625,-7,-6623971100487221645454071799092590193724820221807877490354328701,2710505431213761085018632002174854278564453125,-63,-19642141300437387962584435881892631956537697586321025225425500879,2710505431213761085018632002174854278564453125,-65,52982191799578681754109552754862139512632356525993519242989088499,2710505431213761085018632002174854278564453125,-65,12394254962338079133688994932231677184250540131905658780824425757,2710505431213761085018632002174854278564453125,-62,-32107596161026105246886449046745391532506057549413409472124704641,2710505431213761085018632002174854278564453125,-65,1466520058140638250094687273096681585033660861314504569338903563,108420217248550443400745280086994171142578125,-65,-6623971100487221645404071799092590193724820221807877490354328701,2710505431213761085018632002174854278564453125,-63,-19642141300437387962484435881892631956537697586321025225425500879,2710505431213761085018632002174854278564453125,-65,12394254962338079133713994932231677184250540131905658780824425757,2710505431213761085018632002174854278564453125,-62,-32107596161026105246686449046745391532506057549413409472124704641,2710505431213761085018632002174854278564453125,-65,1466520058140638250102687273096681585033660861314504569338903563,108420217248550443400745280086994171142578125,-65,-71419699,955110943,4,-3273823,2766689,-3,162381435,612966091,0,17642857,185547985,3,417380539,419153475,0,-64858288107660333829360899447,931322574615478515625,-30,50000001,186264514923095703125,-28,-1357890497565732246286086350569,931322574615478515625,-31,1,931322574615478515625,-31,-5865447474200522511056918923833,931322574615478515625,-31,-6107355864811133200795228628231,931322574615478515625,-31,-155021525587467293839368907887,931322574615478515625,-30,-77510762793424595532330943257,931322574615478515625,-29,-123973386540593244279893842529,931322574615478515625,-30,-15496673317562569137653335851,931322574615478515625,-27,-2048117888487654433543172703,931322574615478515625,-30,-2048117888133813573446554031,931322574615478515625,-30,1468672400576808143481227954729,931322574615478515625,-30,734336200288715518661578030659,931322574615478515625,-29,605312493909686211486063306323,186264514923095703125,-30,1513281234774483339022212093961,931322574615478515625,-29,2998557274503931204506715325231,931322574615478515625,-30,1499278637252291350546445378481,931322574615478515625,-29,1975113626772867769798586909097,931322574615478515625,-29,1975113626773214519359689337229,931322574615478515625,-29,1656729093093123268055883179087,931322574615478515625,-29,3313458186186619225169860834689,931322574615478515625,-30,212031789295990812795625992153,186264514923095703125,-29,1060158946480140408506434434999,931322574615478515625,-29,1116431248987993807737448433119,931322574615478515625,-28,2232862497976201495787973786213,931322574615478515625,-29,-608073232337586313903080731467,931322574615478515625,-29,-608073201266285285069771184803,931322574615478515625,-29,3141592128580330694513623504687,931322574615478515625,-30,3141593178599255782369792077081,931322574615478515625,-30,1040980106848087230221053116131,931322574615478515625,-29,2081961134809336011302732513571,931322574615478515625,-30,43244433,78125,-7,1,1953125,-9,-336773327,931322574615478515625,-27,-1347093247,931322574615478515625,-29,1347093247,931322574615478515625,-29,336773327,931322574615478515625,-27]
def rat (i : ℕ) : ℚ := (rationalTape.getD (3*i) 0 : ℚ)/(rationalTape.getD (3*i+1) 1 : ℚ)*(2:ℚ)^(rationalTape.getD (3*i+2) 0)
def geometry : GeometryFormat where
  heads := [((-50/503),2)]
  e := (649/503)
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
def cuts : List (Scalar n) := [.param 1,.const (-50/503),.const 0,.param 2,.param 3,.const 1,.const (649/503)]
def traceSamples : List Signs.TraceSample := [⟨(rat 12),.beforeProbe,[true,true]⟩,⟨(rat 13),.beforeProbe,[true,true]⟩,⟨(-25/503),.beforeProbe,[true,true]⟩,⟨(rat 14),.beforeProbe,[true,true]⟩,⟨(rat 15),.probeBand,[false,true]⟩,⟨(rat 16),.afterProbe,[false,false]⟩,⟨(576/503),.afterProbe,[false,false]⟩,⟨(1152/503),.afterProbe,[false,false]⟩]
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
  events := ![.charge 4 true,.charge 2 true,.band (2) false true 2 true 2 2 false false false false,.charge 1 false,.charge 1 false]
  labels := ![-2,2,4,4,3,2]
  baselines := ![1,1,2,2,(3/2),1]
  left := ![true,false,false,false,false,false]
  taylorBoxes := phaseTaylor
theorem phase_plan_check : phasePlan.check=true := by decide +kernel
def leaves : List (ValueLeaf n) := [.V (.param 1),.V (.const (-50/503)),.V (.const 0),.V (.param 2),.V (.const 1),.V (.param 3),.V (.const (649/503)),.reW (.param 2),.imW (.param 2),.imW (.param 3),.imW (.param 1),.imPhaseInf,.L]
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
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row17
