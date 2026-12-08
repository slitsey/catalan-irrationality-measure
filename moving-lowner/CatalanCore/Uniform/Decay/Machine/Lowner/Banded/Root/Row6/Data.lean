module
public import CatalanMeasure.CellCert.RawInts
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.GeometryMatch
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhasePlan
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Shapes

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row6
open SolveAux CoverAux Band Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
-- Generated from row6-ivt.json; source SHA256 8fc57117e16346ccb82fd1e477bf3d01bc08e4d4986e5d53fc1e6556dc34e029.
def rationalTape : List ℤ := raw_ints% [-1003857581568820836642139688200619126736712841461836853,1387778780781445675529539585113525390625,-54,-2788625742106870291,19073486328125,-19,-1434824659457324916387404191664715485670628369991626837,277555756156289135105907917022705078125,-55,-1433537912930436042849071915842298174751150013097072379,277555756156289135105907917022705078125,-55,659812960160807958215953779523147280095899544782643609,55511151231257827021181583404541015625,-54,23333437502755608447307009938029444676142859887880413,11102230246251565404236316680908203125,-51,-2801387756967381781797238600160442211327704503574452437,277555756156289135105907917022705078125,-55,3779696344180465735122759734698575341872758979504573247,277555756156289135105907917022705078125,-55,-1003857581568820836592139688200619126736712841461836853,1387778780781445675529539585113525390625,-54,-6971564355267175727,95367431640625,-18,-1434824659457324916187404191664715485670628369991626837,277555756156289135105907917022705078125,-55,-1433537912930436042649071915842298174751150013097072379,277555756156289135105907917022705078125,-55,23333437502755608447807009938029444676142859887880413,11102230246251565404236316680908203125,-51,-2801387756967381781597238600160442211327704503574452437,277555756156289135105907917022705078125,-55,3779696344180465735322759734698575341872758979504573247,277555756156289135105907917022705078125,-55,-24805843,21693243,0,-8923643,995538635,4,-18695271,536506519,2,254730671,772129941,0,649064317,203704651,-2,336329961,86981699,-2,-174293583645410603976254214979,931322574615478515625,-30,10000000139,931322574615478515625,-29,-37653372108368613866681232493,37252902984619140625,-30,10000000139,931322574615478515625,-30,-7679553707774613751750700280113,931322574615478515625,-31,1,931322574615478515625,-31,-12226490693933823529411764705883,931322574615478515625,-31,-8161327030812324929971988795519,931322574615478515625,-31,-41613131192337048099130233487,931322574615478515625,-28,-4161313119056152292006512571,186264514923095703125,-27,-41576428367717830381176049509,931322574615478515625,-28,-166305713467226381122702117401,931322574615478515625,-30,-34775092627190969843836130747,931322574615478515625,-28,-139100370502683450451494945949,931322574615478515625,-30,-10767902423738256884785198663,931322574615478515625,-27,-43071609691450496387307507557,931322574615478515625,-29,451291899135362255259946388823,931322574615478515625,-28,1805167596560030653844738970733,931322574615478515625,-30,1504771629301874274082863303549,931322574615478515625,-29,3009543258623205422499865147119,931322574615478515625,-30,2774859516895526312385948998827,931322574615478515625,-30,2774859516905357143443963301463,931322574615478515625,-30,3732963977188880618164556306071,931322574615478515625,-30,1866481988598445178573167521629,931322574615478515625,-29,177258669464758156577710115347,186264514923095703125,-28,3545173389308537985305566749859,931322574615478515625,-30,2570305339988140245635575933481,931322574615478515625,-30,1285152670000757549598396393183,931322574615478515625,-29,4101013118828078687677223530427,931322574615478515625,-30,2050506559419524479109433330837,931322574615478515625,-29,-1271121620501747865901437532719,931322574615478515625,-30,-158890182598129662363624359369,931322574615478515625,-27,3141591630311332335837653819949,931322574615478515625,-30,3141593676868263176879596235559,931322574615478515625,-30,1060713509151641750734450317373,931322574615478515625,-29,265178609487745796847589872609,931322574615478515625,-27,3894529,15625,-6,1,390625,-8,-68619529,186264514923095703125,-23,-43916018421,931322574615478515625,-30,43916018421,931322574615478515625,-30,68619529,186264514923095703125,-23]
def rat (i : ℕ) : ℚ := (rationalTape.getD (3*i) 0 : ℚ)/(rationalTape.getD (3*i+1) 1 : ℚ)*(2:ℚ)^(rationalTape.getD (3*i+2) 0)
def geometry : GeometryFormat where
  heads := [(0,1),((-13/238),1),((-13/96),1)]
  e := (39/32)
  oldBand := true
  openedProbe := true
  selectedRight := false
  halfOrder := 2
  halfOrder_pos := by decide
  rho := (8863/1250)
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
def cuts : List (Scalar n) := [.param 2,.param 3,.const (-13/96),.const (-13/238),.const 0,.param 4,.param 5,.const 1,.const (39/32)]
def traceSamples : List Signs.TraceSample := [⟨(rat 15),.beforeProbe,[true,true,true,true]⟩,⟨(rat 16),.oldBand,[false,true,true,true]⟩,⟨(rat 17),.beforeProbe,[false,false,true,true]⟩,⟨(-2171/22848),.beforeProbe,[false,false,true,true]⟩,⟨(-13/476),.beforeProbe,[false,false,true,true]⟩,⟨(rat 18),.beforeProbe,[false,false,true,true]⟩,⟨(rat 19),.probeBand,[false,false,false,true]⟩,⟨(rat 20),.afterProbe,[false,false,false,false]⟩,⟨(71/64),.afterProbe,[false,false,false,false]⟩,⟨(71/32),.afterProbe,[false,false,false,false]⟩]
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
def leaves : List (ValueLeaf n) := [.V (.param 2),.V (.const (-13/96)),.V (.const (-13/238)),.V (.const 0),.V (.param 4),.V (.const 1),.V (.param 5),.V (.const (39/32)),.reW (.param 4),.imW (.param 4),.imW (.param 5),.imW (.param 2),.imPhaseInf,.L]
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
def rate : ℚ := (rat 57)
def rho : ℚ := (8863/1250)
def loss : ℚ := (rat 58)
theorem values_check : values.check rho loss boxLo boxHi valueIntervals piInterval=true := by decide +kernel
def periodInterval0 : RatInterval := ⟨(rat 59),(rat 60)⟩
def periodInterval1 : RatInterval := ⟨(rat 61),(rat 62)⟩
/-- The emitter asserts no integral evaluation. These fields are filled
by separately checked value and period certificates. -/
structure IntegralEvidence {D : ClassDRationalDesign} (a : NumbersAlgebra D) (x : Fin n → ℝ)
    (a0 a1 : NumbersAlgebra D) where
  values : ∀ i,(valueIntervals i).Contains (actualValues leaves a x i)
  periodLo : (periodInterval0).Contains (a0.U a0.old.1)
  periodHi : (periodInterval1).Contains (a1.U a1.old.1)
theorem period_lo_check : periodInterval0.strictNegative=true := by decide +kernel
theorem period_hi_check : periodInterval1.strictPositive=true := by decide +kernel
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row6
