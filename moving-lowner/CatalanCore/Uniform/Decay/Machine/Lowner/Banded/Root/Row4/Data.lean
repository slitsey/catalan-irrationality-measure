module
public import CatalanMeasure.CellCert.RawInts
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.GeometryMatch
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhasePlan
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Shapes

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row4
open SolveAux CoverAux Band Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
-- Generated from row4-ivt.json; source SHA256 c3f4456dd86cbbb7147f1f8820a4f2020748154505a56c0c762fd94360b1ae3f.
def rationalTape : List ℤ := raw_ints% [-4631809896229097437087386613909540075508945063826459983,4163336342344337026588618755340576171875,-55,-23406981462461849999,95367431640625,-20,-658277219442500526681363456697729030828494921433652691,277555756156289135105907917022705078125,-54,-1315761400337597998019277459530348990814453219710753959,277555756156289135105907917022705078125,-55,1564968877950767514056540225028233850717458553787752261,277555756156289135105907917022705078125,-53,1862825073702713942200912746357436064463564949586136923,55511151231257827021181583404541015625,-55,-652327343934781586707915187375478635352515202805624479,277555756156289135105907917022705078125,-53,3604075006754889715623265623987419219518255832040958353,277555756156289135105907917022705078125,-55,-4631809896229097434587386613909540075508945063826459983,4163336342344337026588618755340576171875,-55,-23406981462461849979,95367431640625,-20,-658277219442500525681363456697729030828494921433652691,277555756156289135105907917022705078125,-54,-1315761400337597996019277459530348990814453219710753959,277555756156289135105907917022705078125,-55,1862825073702713942600912746357436064463564949586136923,55511151231257827021181583404541015625,-55,-652327343934781586207915187375478635352515202805624479,277555756156289135105907917022705078125,-53,3604075006754889717623265623987419219518255832040958353,277555756156289135105907917022705078125,-55,-531211629,234705551,-1,-125331043,952249279,0,-30519851,235952581,0,43765355,34957049,-2,657925853,844902807,0,540522059,279858419,-1,-82066712289796357436626197521,931322574615478515625,-29,200000002443,931322574615478515625,-30,-1018401114746704178027737357729,931322574615478515625,-30,100000001151,931322574615478515625,-30,-1579805149601086595003228254349,186264514923095703125,-31,1,931322574615478515625,-31,-98284341710287416569284402171,7450580596923828125,-31,-8156809811397771654931210746523,931322574615478515625,-31,-151202677606050993303854150583,931322574615478515625,-30,-120962142056883347100641001,1490116119384765625,-29,-30231509309585299823827789617,186264514923095703125,-30,-151157546515840670410326647303,931322574615478515625,-30,-116950374343687669585520033649,931322574615478515625,-30,-4678014972950244061136705487,37252902984619140625,-30,-21586626694388004513673490083,931322574615478515625,-28,-86346506754300062458211405127,931322574615478515625,-30,402143555443495348995132907027,931322574615478515625,-28,1608574221833076864828666780323,931322574615478515625,-30,179101831889829123315125279539,931322574615478515625,-26,179101831894974565264251655101,931322574615478515625,-26,131831395992989197564961619839,186264514923095703125,-28,1318313959963710474764521268321,931322574615478515625,-29,3371830250865783586581960877761,931322574615478515625,-30,3371830250984053900755865673231,931322574615478515625,-30,3365977723848835393334634803661,931322574615478515625,-30,420747215492948078654159296843,931322574615478515625,-27,299521648507453221269309585127,931322574615478515625,-27,1198086594077187501758907525821,931322574615478515625,-29,2040250596143380192381414958027,931322574615478515625,-29,2040250596183570408349992444839,931322574615478515625,-29,-1209020406466168919710289972877,931322574615478515625,-30,-604510123593759988579985119271,931322574615478515625,-29,3141591658140541135934263404087,931322574615478515625,-30,628318729807828021714610714251,186264514923095703125,-30,1011760011850831565639284901941,931322574615478515625,-29,15808763778573585383800006871,931322574615478515625,-23,1,78125,-7,-113334844813,931322574615478515625,-28,-226662129683,931322574615478515625,-29,226662129683,931322574615478515625,-29,113334844813,931322574615478515625,-28]
def rat (i : ℕ) : ℚ := (rationalTape.getD (3*i) 0 : ℚ)/(rationalTape.getD (3*i+1) 1 : ℚ)*(2:ℚ)^(rationalTape.getD (3*i+2) 0)
def geometry : GeometryFormat where
  heads := [(0,1),((-2/63),1),((-15/118),1)]
  e := (101/87)
  oldBand := true
  openedProbe := true
  selectedRight := false
  halfOrder := 2
  halfOrder_pos := by decide
  rho := (168299/25000)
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
def cuts : List (Scalar n) := [.param 2,.param 3,.const (-15/118),.const (-2/63),.const 0,.param 4,.param 5,.const 1,.const (101/87)]
def traceSamples : List Signs.TraceSample := [⟨(rat 15),.beforeProbe,[true,true,true,true]⟩,⟨(rat 16),.oldBand,[false,true,true,true]⟩,⟨(rat 17),.beforeProbe,[false,false,true,true]⟩,⟨(-1181/14868),.beforeProbe,[false,false,true,true]⟩,⟨(-1/63),.beforeProbe,[false,false,true,true]⟩,⟨(rat 18),.beforeProbe,[false,false,true,true]⟩,⟨(rat 19),.probeBand,[false,false,false,true]⟩,⟨(rat 20),.afterProbe,[false,false,false,false]⟩,⟨(94/87),.afterProbe,[false,false,false,false]⟩,⟨(188/87),.afterProbe,[false,false,false,false]⟩]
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
def leaves : List (ValueLeaf n) := [.V (.param 2),.V (.const (-15/118)),.V (.const (-2/63)),.V (.const 0),.V (.param 4),.V (.const 1),.V (.param 5),.V (.const (101/87)),.reW (.param 4),.imW (.param 4),.imW (.param 5),.imW (.param 2),.imPhaseInf,.L]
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
def rate : ℚ := (18299/5000)
def rho : ℚ := (168299/25000)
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
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row4
