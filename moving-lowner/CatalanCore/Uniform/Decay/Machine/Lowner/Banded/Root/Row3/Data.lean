module
public import CatalanMeasure.CellCert.RawInts
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.GeometryMatch
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhasePlan
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Shapes

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row3
open SolveAux CoverAux Band Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
-- Generated from row3-ivt.json; source SHA256 6d0025268039283b2f623ed08841fe832ea8110b95dbf07209402522ca51478b.
def rationalTape : List ℤ := raw_ints% [-279193910201272381152707354532062604558584555302042644720542949,108420217248550443400745280086994171142578125,-66,-24921495482995217469,95367431640625,-20,-1746868825709693443575827101759121987209919480407830894358654357,2710505431213761085018632002174854278564453125,-62,-2791401641491959882828104990108644474443700838683077467837030367,542101086242752217003726400434970855712890625,-65,63720653722144100747583347608960392442325151272759710475933203361,2710505431213761085018632002174854278564453125,-65,3690361534145731667951027650268738131080504124316468898747167361,108420217248550443400745280086994171142578125,-65,-27368835171076191128287529022315870610787839805000166920182499523,2710505431213761085018632002174854278564453125,-65,36666077366468057549382294378245690436438341529710981353670474107,2710505431213761085018632002174854278564453125,-65,-279193910201272380992707354532062604558584555302042644720542949,108420217248550443400745280086994171142578125,-66,-24921495482995217449,95367431640625,-20,-1746868825709693441075827101759121987209919480407830894358654357,2710505431213761085018632002174854278564453125,-62,-2791401641491959878828104990108644474443700838683077467837030367,542101086242752217003726400434970855712890625,-65,3690361534145731668751027650268738131080504124316468898747167361,108420217248550443400745280086994171142578125,-65,-27368835171076191108287529022315870610787839805000166920182499523,2710505431213761085018632002174854278564453125,-65,36666077366468057569382294378245690436438341529710981353670474107,2710505431213761085018632002174854278564453125,-65,-867903061,761485797,0,-15687765,898627417,3,-132448877,496642205,-1,151013789,236993471,-1,230556557,591247627,1,405183125,421497089,0,-360622041070007428543597577583,931322574615478515625,-31,400000004131,931322574615478515625,-31,-2121735633548725442203839165099,931322574615478515625,-31,200000002303,931322574615478515625,-31,-8089866878171792006798626321801,931322574615478515625,-31,1,931322574615478515625,-31,-12479391200116260670907418104107,931322574615478515625,-31,-1644087278394700954607442041691,186264514923095703125,-31,-31380745404200940181625697949,186264514923095703125,-30,-19612965873089147854218579923,931322574615478515625,-27,-156529852178394244492644127511,931322574615478515625,-30,-156529852136582609638259836411,931322574615478515625,-30,-68195427892426408987652256561,931322574615478515625,-29,-136390855756849891155384311109,931322574615478515625,-30,-9786941134034209555992160127,931322574615478515625,-27,-1223367641489198292864492121,931322574615478515625,-24,1695847258588016770452843479883,931322574615478515625,-30,847923629325835028249079753607,931322574615478515625,-29,117640652371674784301609405587,37252902984619140625,-30,117640652374921237970501129171,37252902984619140625,-30,2677188642842609561554073401787,931322574615478515625,-30,669297160726196832325420388739,931322574615478515625,-28,3456696099517138298944389071867,931322574615478515625,-30,1728348049818195335582687499149,931322574615478515625,-29,1719335899545092438674753426699,931322574615478515625,-29,687734359838507614530758046171,186264514923095703125,-30,621985691171413533542806145427,931322574615478515625,-28,2487942764788007326686676638663,931322574615478515625,-30,4078465530744515433576603226003,931322574615478515625,-30,815693106164626670908563054989,186264514923095703125,-30,-247397544520805798648931014783,186264514923095703125,-30,-1236987563644334539039156145077,931322574615478515625,-30,78539791173751282210147030823,186264514923095703125,-27,78539841505740865996196248363,186264514923095703125,-27,1028527404003281135334444103487,931322574615478515625,-29,1028528297639947939218896822759,931322574615478515625,-29,1,78125,-7,-19051021003,37252902984619140625,-30,-119065144613,931322574615478515625,-28,119065144613,931322574615478515625,-28,19051021003,37252902984619140625,-30]
def rat (i : ℕ) : ℚ := (rationalTape.getD (3*i) 0 : ℚ)/(rationalTape.getD (3*i+1) 1 : ℚ)*(2:ℚ)^(rationalTape.getD (3*i+2) 0)
def geometry : GeometryFormat where
  heads := [(0,1),((-15/236),1),((-15/118),1)]
  e := (101/87)
  oldBand := true
  openedProbe := true
  selectedRight := false
  halfOrder := 2
  halfOrder_pos := by decide
  rho := (137547/20000)
  enough := by decide +kernel
abbrev n := geometry.unknownCount
instance : NeZero n := ⟨by decide +kernel⟩
def coordinates : CoordinateLayout n where
  oldBand := true
  openedProbe := true
  selectedRight := false
  oldLeft := .param 2
  oldRight := .param 3
  probeLeft := .param 4
  probeRight := .param 5
def family : AlgebraicFamily n where
  coordinates := coordinates
  xi := .param 6
  eta := .param 7
  leading := geometry.A.re
  endpoint := geometry.e
  heads := geometry.heads
  numerator := geometry.N.map ComplexScalar.re
  hRoots := []
def boxLo : Fin n → ℚ := ![(rat 0),(rat 1),(rat 2),(rat 3),(rat 4),(rat 5),(rat 6),(rat 7)]
def boxHi : Fin n → ℚ := ![(rat 8),(rat 9),(rat 10),(rat 11),(rat 4),(rat 12),(rat 13),(rat 14)]
def parameterLo : ℚ := (rat 0)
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
theorem algebra_guard_18 : (family.basicGuards.get ⟨18,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_19 : (family.basicGuards.get ⟨19,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_20 : (family.basicGuards.get ⟨20,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_21 : (family.basicGuards.get ⟨21,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_22 : (family.basicGuards.get ⟨22,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_23 : (family.basicGuards.get ⟨23,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_24 : (family.basicGuards.get ⟨24,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_25 : (family.basicGuards.get ⟨25,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_26 : (family.basicGuards.get ⟨26,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_27 : (family.basicGuards.get ⟨27,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_28 : (family.basicGuards.get ⟨28,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
theorem algebra_guard_29 : (family.basicGuards.get ⟨29,by decide +kernel⟩).check boxLo boxHi (fun i=>Fin.elim0 i)=true := by decide +kernel
def cuts : List (Scalar n) := [.param 2,.param 3,.const (-15/118),.const (-15/236),.const 0,.param 4,.param 5,.const 1,.const (101/87)]
def traceSamples : List Signs.TraceSample := [⟨(rat 15),.beforeProbe,[true,true,true,true]⟩,⟨(rat 16),.oldBand,[false,true,true,true]⟩,⟨(rat 17),.beforeProbe,[false,false,true,true]⟩,⟨(-45/472),.beforeProbe,[false,false,true,true]⟩,⟨(-15/472),.beforeProbe,[false,false,true,true]⟩,⟨(rat 18),.beforeProbe,[false,false,true,true]⟩,⟨(rat 19),.probeBand,[false,false,false,true]⟩,⟨(rat 20),.afterProbe,[false,false,false,false]⟩,⟨(94/87),.afterProbe,[false,false,false,false]⟩,⟨(188/87),.afterProbe,[false,false,false,false]⟩]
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
theorem trace_sample_9 : Signs.sampleCheck family (traceSamples.get ⟨9,by decide +kernel⟩) boxLo boxHi=true := by decide +kernel
def phaseTaylor : List Row2.Value.Ball := [⟨(rat 21),(rat 22)⟩,⟨(rat 23),(rat 24)⟩,⟨(rat 25),(rat 26)⟩,⟨(rat 27),(rat 26)⟩,⟨(rat 28),(rat 26)⟩,⟨-1,0⟩]
def phasePlan : Phase.Plan 7 where
  events := ![.band (-1) false false 1 true 1 1 false false true false,.charge 2 true,.charge 2 true,.charge 4 true,.band (2) false true 2 true 2 2 false false false false,.charge 1 false,.charge 1 false]
  labels := ![-2,-4,-2,0,4,4,3,2]
  baselines := ![1,1,1,1,2,2,(3/2),1]
  left := ![true,false,false,false,false,false,false,false]
  taylorBoxes := phaseTaylor
theorem phase_plan_check : phasePlan.check=true := by decide +kernel
def leaves : List (ValueLeaf n) := [.V (.param 2),.V (.const (-15/118)),.V (.const (-15/236)),.V (.const 0),.V (.param 4),.V (.const 1),.V (.param 5),.V (.const (101/87)),.reW (.param 4),.imW (.param 4),.imW (.param 5),.imW (.param 2),.imPhaseInf,.L]
instance : NeZero leaves.length := ⟨by decide +kernel⟩
def valueIntervals : Fin leaves.length → RatInterval := ![⟨(rat 29),(rat 30)⟩,⟨(rat 31),(rat 32)⟩,⟨(rat 33),(rat 34)⟩,⟨(rat 35),(rat 36)⟩,⟨(rat 37),(rat 38)⟩,⟨(rat 39),(rat 40)⟩,⟨(rat 41),(rat 42)⟩,⟨(rat 43),(rat 44)⟩,⟨(rat 45),(rat 46)⟩,⟨(rat 47),(rat 48)⟩,⟨(rat 49),(rat 50)⟩,⟨(rat 51),(rat 52)⟩,⟨(rat 53),(rat 54)⟩,⟨(rat 55),(rat 56)⟩]
def values : ValueLayout n where
  leaves := leaves
  J := .param 2
  probeLeft := .param 4
  junctionIm := 11
  probeRe := 8
  levelLeaf := 13
  phaseIm := 12
  junctionIm_query := rfl
  probeRe_query := rfl
  level_query := rfl
  phaseIm_query := rfl
def piInterval : RatInterval := ⟨3141592653589793238/1000000000000000000,3141592653589793239/1000000000000000000⟩
def rate : ℚ := (371321/100000)
def rho : ℚ := (137547/20000)
def loss : ℚ := (rat 57)
theorem values_check : values.check rho loss boxLo boxHi valueIntervals piInterval=true := by decide +kernel
def periodInterval0 : RatInterval := ⟨(rat 58),(rat 59)⟩
def periodInterval1 : RatInterval := ⟨(rat 60),(rat 61)⟩
/-- The emitter asserts no integral evaluation. These fields are filled
by separately checked value and period certificates. -/
structure IntegralEvidence {D : ClassDRationalDesign} (a : NumbersAlgebra D) (x : Fin n → ℝ)
    (a0 a1 : NumbersAlgebra D) where
  values : ∀ i,(valueIntervals i).Contains (actualValues leaves a x i)
  periodLo : (periodInterval0).Contains (a0.U a0.old.1)
  periodHi : (periodInterval1).Contains (a1.U a1.old.1)
theorem period_lo_check : periodInterval0.strictNegative=true := by decide +kernel
theorem period_hi_check : periodInterval1.strictPositive=true := by decide +kernel
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row3
