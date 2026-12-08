module
public import CatalanMeasure.CellCert.RawInts
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.GeometryMatch
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhasePlan
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards
public import CatalanCore.Uniform.Content.Shape.Alt

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row18
open SolveAux CoverAux Band Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
-- Generated from row18-ivt.json; source SHA256 4d47b00a767cd51959aafe2b2bfab4375703313a84a3dffe876a2077546460b8.
def rationalTape : List ℤ := raw_ints% [-3479822795261679647932652238896201271545670335461138723,1387778780781445675529539585113525390625,-56,-280986251593120140591,476837158203125,-21,-309168773195368236326622578879351598611356365208664657,277555756156289135105907917022705078125,-53,-1232549748903240773664210627334027272126074275657686477,277555756156289135105907917022705078125,-55,7516933670227271393160400892580196538375008629242187393,277555756156289135105907917022705078125,-55,8438300167430670314539474050313613816394975080021833777,277555756156289135105907917022705078125,-55,-270985358285663756815150702032577112954845647669689319,55511151231257827021181583404541015625,-54,1913098112031820341905442779728696411126595273486928801,277555756156289135105907917022705078125,-54,-3479822795261679647912652238896201271545670335461138723,1387778780781445675529539585113525390625,-56,-280986251593120140589,476837158203125,-21,-309168773195368236321622578879351598611356365208664657,277555756156289135105907917022705078125,-53,-1232549748903240773644210627334027272126074275657686477,277555756156289135105907917022705078125,-55,8438300167430670314559474050313613816394975080021833777,277555756156289135105907917022705078125,-55,-270985358285663756813150702032577112954845647669689319,55511151231257827021181583404541015625,-54,1913098112031820341915442779728696411126595273486928801,277555756156289135105907917022705078125,-54,-558977407,994916027,1,-385165,779931,-2,-24814237,130603723,-1,43615511,58023009,-1,532629509,166913727,-2,406265939,440676131,0,-443296659993033323241357018411,931322574615478515625,-31,4000000079,931322574615478515625,-31,-2126945199313149735629657220071,931322574615478515625,-31,2000000041,931322574615478515625,-31,-7807785945948587981862819193313,931322574615478515625,-31,1,931322574615478515625,-31,-12167564607122685396788282620943,931322574615478515625,-31,-8113023656399447420272216674069,931322574615478515625,-31,-172850490860469220354628419309,931322574615478515625,-30,-43212622714877189681829545461,931322574615478515625,-28,-32584351891758464456730089569,186264514923095703125,-30,-81460879729296543411141627293,931322574615478515625,-29,-53640277267299402347974977401,931322574615478515625,-29,-6705034658377956525658999039,931322574615478515625,-26,5320784257372382050948298971,37252902984619140625,-26,21283137029507953044337870731,37252902984619140625,-28,303261017744639994454268668853,186264514923095703125,-29,1516305088723986213314585284931,931322574615478515625,-29,616711851327443345307907705613,931322574615478515625,-28,2466847405311283528842005479757,931322574615478515625,-30,709858370132537116249711231481,186264514923095703125,-30,887322962665991117386401564311,931322574615478515625,-28,1837128348969411266445747057387,931322574615478515625,-29,1837128348969980029909582036711,931322574615478515625,-29,3057544725740223847444996048873,931322574615478515625,-30,1528772362870680687165535611101,931322574615478515625,-29,903876849221607622372659549933,931322574615478515625,-28,3615507396887746281317030197791,931322574615478515625,-30,-1308458382310099194293398461441,931322574615478515625,-30,-261691658234729951027879211527,186264514923095703125,-30,1570795907790178741629056374169,931322574615478515625,-29,196349593224951812104201094441,931322574615478515625,-26,133240482746194603957814512959,931322574615478515625,-26,426369797708959672036393971749,186264514923095703125,-30,1841503,15625,-5,1,1953125,-9,-1852873109,931322574615478515625,-29,-3705700179,931322574615478515625,-30,3705700179,931322574615478515625,-30,1852873109,931322574615478515625,-29]
def rat (i : ℕ) : ℚ := (rationalTape.getD (3*i) 0 : ℚ)/(rationalTape.getD (3*i+1) 1 : ℚ)*(2:ℚ)^(rationalTape.getD (3*i+2) 0)
def geometry : GeometryFormat where
  heads := [(0,1),((-27200/407543),2)]
  e := (3703/3209)
  oldBand := true
  openedProbe := true
  selectedRight := false
  halfOrder := 2
  halfOrder_pos := by decide
  rho := (183713/25000)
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
def cuts : List (Scalar n) := [.param 2,.param 3,.const (-27200/407543),.const 0,.param 4,.param 5,.const 1,.const (3703/3209)]
def traceSamples : List Signs.TraceSample := [⟨(rat 15),.beforeProbe,[true,true,true,true]⟩,⟨(rat 16),.oldBand,[false,true,true,true]⟩,⟨(rat 17),.beforeProbe,[false,false,true,true]⟩,⟨(-13600/407543),.beforeProbe,[false,false,true,true]⟩,⟨(rat 18),.beforeProbe,[false,false,true,true]⟩,⟨(rat 19),.probeBand,[false,false,false,true]⟩,⟨(rat 20),.afterProbe,[false,false,false,false]⟩,⟨(3456/3209),.afterProbe,[false,false,false,false]⟩,⟨(6912/3209),.afterProbe,[false,false,false,false]⟩]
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
def phaseTaylor : List Row2.Value.Ball := [⟨(rat 21),(rat 22)⟩,⟨(rat 23),(rat 24)⟩,⟨(rat 25),(rat 26)⟩,⟨(rat 27),(rat 26)⟩,⟨(rat 28),(rat 26)⟩,⟨-1,0⟩]
def phasePlan : Phase.Plan 6 where
  events := ![.band (-1) false false 1 true 1 1 false false true false,.charge 4 true,.charge 4 true,.band (2) false true 2 true 2 2 false false false false,.charge 1 false,.charge 1 false]
  labels := ![-2,-4,0,4,4,3,2]
  baselines := ![1,1,1,2,2,(3/2),1]
  left := ![true,false,false,false,false,false,false]
  taylorBoxes := phaseTaylor
theorem phase_plan_check : phasePlan.check=true := by decide +kernel
def leaves : List (ValueLeaf n) := [.V (.param 2),.V (.const (-27200/407543)),.V (.const 0),.V (.param 4),.V (.const 1),.V (.param 5),.V (.const (3703/3209)),.reW (.param 4),.imW (.param 4),.imW (.param 5),.imW (.param 2),.imPhaseInf,.L]
instance : NeZero leaves.length := ⟨by decide +kernel⟩
def valueIntervals : Fin leaves.length → RatInterval := ![⟨(rat 29),(rat 30)⟩,⟨(rat 31),(rat 32)⟩,⟨(rat 33),(rat 34)⟩,⟨(rat 35),(rat 36)⟩,⟨(rat 37),(rat 38)⟩,⟨(rat 39),(rat 40)⟩,⟨(rat 41),(rat 42)⟩,⟨(rat 43),(rat 44)⟩,⟨(rat 45),(rat 46)⟩,⟨(rat 47),(rat 48)⟩,⟨(rat 49),(rat 50)⟩,⟨(rat 51),(rat 52)⟩,⟨(rat 53),(rat 54)⟩]
def values : ValueLayout n where
  leaves := leaves
  J := .param 2
  probeLeft := .param 4
  junctionIm := 10
  probeRe := 7
  levelLeaf := 12
  phaseIm := 11
  junctionIm_query := rfl
  probeRe_query := rfl
  level_query := rfl
  phaseIm_query := rfl
def piInterval : RatInterval := ⟨3141592653589793238/1000000000000000000,3141592653589793239/1000000000000000000⟩
def rate : ℚ := (rat 55)
def rho : ℚ := (183713/25000)
def loss : ℚ := (rat 56)
theorem values_check : values.check rho loss boxLo boxHi valueIntervals piInterval=true := by decide +kernel
def periodInterval0 : RatInterval := ⟨(rat 57),(rat 58)⟩
def periodInterval1 : RatInterval := ⟨(rat 59),(rat 60)⟩
/-- The emitter asserts no integral evaluation. These fields are filled
by separately checked value and period certificates. -/
structure IntegralEvidence {D : ClassDRationalDesign} (a : NumbersAlgebra D) (x : Fin n → ℝ)
    (a0 a1 : NumbersAlgebra D) where
  values : ∀ i,(valueIntervals i).Contains (actualValues leaves a x i)
  periodLo : (periodInterval0).Contains (a0.U a0.old.1)
  periodHi : (periodInterval1).Contains (a1.U a1.old.1)
theorem period_lo_check : periodInterval0.strictNegative=true := by decide +kernel
theorem period_hi_check : periodInterval1.strictPositive=true := by decide +kernel
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row18
