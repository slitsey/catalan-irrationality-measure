module
public import CatalanMeasure.CellCert.RawInts
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.GeometryMatch
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhasePlan
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Shapes

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row8
open SolveAux CoverAux Band Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
-- Generated from row8-ivt.json; source SHA256 47695cd662fba0ee0bd6ea358391fb85b9d9ecd445aa8f417b56c721ef0d15bb.
def rationalTape : List ℤ := raw_ints% [-29701160022252536441,100000000000000000000,-227020785101197432110449151619704765231349378583011759,1000000000000000000000000000000000000000000000000000000,390076051090489203735883803811987352355830577230747077,625000000000000000000000000000000000000000000000000000,4572201536984292743221460620094553497549398504461274041,5000000000000000000000000000000000000000000000000000000,-3421494143494885478153438489943485193066383841344977551,10000000000000000000000000000000000000000000000000000000,3733150598161336232878814294900005317268125740454516761,10000000000000000000000000000000000000000000000000000000,-29701160022252536421,100000000000000000000,-227020785101197432010449151619704765231349378583011759,1000000000000000000000000000000000000000000000000000000,4572201536984292744221460620094553497549398504461274041,5000000000000000000000000000000000000000000000000000000,-3421494143494885476153438489943485193066383841344977551,10000000000000000000000000000000000000000000000000000000,3733150598161336234878814294900005317268125740454516761,10000000000000000000000000000000000000000000000000000000,-496259868,404442919,-38808638,177889445,260054563,833345710,47302346,61489035,928966679,970483828,-96981098010897012394239196343,500000000000000000000000000000,50000000611,500000000000000000000000000000,-371193426759589594152793069787,400000000000000000000000000000,1,2000000000000000000000000000000,-6322134007996347688944841802361,2000000000000000000000000000000,-6260068065796937039137833238797,2000000000000000000000000000000,-78227985392924442672223619183,500000000000000000000000000000,-78227985388248090009054855793,500000000000000000000000000000,-77696237247751095854799284453,500000000000000000000000000000,-15539247449216400955977809791,100000000000000000000000000000,13500179839839466962685009279,1000000000000000000000000000000,13500179864402541907527497653,1000000000000000000000000000000,933199236697656810775011205491,500000000000000000000000000000,933199236711398864812361229609,500000000000000000000000000000,3206382225520692331204118556627,1000000000000000000000000000000,1603191112798753861685707188013,500000000000000000000000000000,2903610198288126045440085962867,1000000000000000000000000000000,2903610198328748844640690132507,1000000000000000000000000000000,746708316247701004577010473703,200000000000000000000000000000,1866770790639544745623551008511,500000000000000000000000000000,3572666833088197851955206080499,1000000000000000000000000000000,1786333416559468248829396789883,500000000000000000000000000000,2655585314648893691435186693999,1000000000000000000000000000000,1327792657339816168284165711581,500000000000000000000000000000,4278406078547337908212472340909,1000000000000000000000000000000,534800759825628977297421468093,125000000000000000000000000000,-1210222739125286026277176475059,1000000000000000000000000000000,-1210222628287576756474336180189,1000000000000000000000000000000,1570796065753816197182065149641,500000000000000000000000000000,785398293917988520629236546023,250000000000000000000000000000,265836491009662101545815316489,125000000000000000000000000000,53167323350126097421292625071,25000000000000000000000000000,1,10000000,-12438078647,40000000000000000000000000000,-155470667293,500000000000000000000000000000,155470667293,500000000000000000000000000000,12438078647,40000000000000000000000000000]
def rat (i : ℕ) : ℚ := (rationalTape.getD (2*i) 0 : ℚ)/(rationalTape.getD (2*i+1) 1 : ℚ)
def geometry : GeometryFormat where
  heads := [(0,1),((-9/43),1)]
  e := (95/82)
  oldBand := false
  openedProbe := true
  selectedRight := false
  halfOrder := 2
  halfOrder_pos := by decide
  rho := (35727/5000)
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
def boxLo : Fin n → ℚ := ![(rat 0),(rat 1),(rat 2),(rat 3),(rat 4),(rat 5)]
def boxHi : Fin n → ℚ := ![(rat 6),(rat 7),(rat 2),(rat 8),(rat 9),(rat 10)]
def parameterLo : ℚ := (rat 1)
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
def cuts : List (Scalar n) := [.param 1,.const (-9/43),.const 0,.param 2,.param 3,.const 1,.const (95/82)]
def traceSamples : List Signs.TraceSample := [⟨(rat 11),.beforeProbe,[true,true]⟩,⟨(rat 12),.beforeProbe,[true,true]⟩,⟨(-9/86),.beforeProbe,[true,true]⟩,⟨(rat 13),.beforeProbe,[true,true]⟩,⟨(rat 14),.probeBand,[false,true]⟩,⟨(rat 15),.afterProbe,[false,false]⟩,⟨(177/164),.afterProbe,[false,false]⟩,⟨(177/82),.afterProbe,[false,false]⟩]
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
def phaseTaylor : List Row2.Value.Ball := [⟨(rat 16),(rat 17)⟩,⟨(rat 18),(rat 19)⟩,⟨(rat 20),(rat 19)⟩,⟨(rat 21),(rat 19)⟩,⟨-1,0⟩]
def phasePlan : Phase.Plan 5 where
  events := ![.charge 2 true,.charge 4 true,.band (2) false true 2 true 2 2 false false false false,.charge 1 false,.charge 1 false]
  labels := ![-2,0,4,4,3,2]
  baselines := ![1,1,2,2,(3/2),1]
  left := ![true,false,false,false,false,false]
  taylorBoxes := phaseTaylor
theorem phase_plan_check : phasePlan.check=true := by decide +kernel
def leaves : List (ValueLeaf n) := [.V (.param 1),.V (.const (-9/43)),.V (.const 0),.V (.param 2),.V (.const 1),.V (.param 3),.V (.const (95/82)),.reW (.param 2),.imW (.param 2),.imW (.param 3),.imW (.param 1),.imPhaseInf,.L]
instance : NeZero leaves.length := ⟨by decide +kernel⟩
def valueIntervals : Fin leaves.length → RatInterval := ![⟨(rat 22),(rat 23)⟩,⟨(rat 24),(rat 25)⟩,⟨(rat 26),(rat 27)⟩,⟨(rat 28),(rat 29)⟩,⟨(rat 30),(rat 31)⟩,⟨(rat 32),(rat 33)⟩,⟨(rat 34),(rat 35)⟩,⟨(rat 36),(rat 37)⟩,⟨(rat 38),(rat 39)⟩,⟨(rat 40),(rat 41)⟩,⟨(rat 42),(rat 43)⟩,⟨(rat 44),(rat 45)⟩,⟨(rat 46),(rat 47)⟩]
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
def rate : ℚ := (47841/12500)
def rho : ℚ := (35727/5000)
def loss : ℚ := (rat 48)
theorem values_check : values.check rho loss boxLo boxHi valueIntervals piInterval=true := by decide +kernel
def periodInterval0 : RatInterval := ⟨(rat 49),(rat 50)⟩
def periodInterval1 : RatInterval := ⟨(rat 51),(rat 52)⟩
/-- The emitter asserts no integral evaluation. These fields are filled
by separately checked value and period certificates. -/
structure IntegralEvidence (a : NumbersAlgebra (Rows.row8Design 1 (by norm_num) (by norm_num))) (x : Fin n → ℝ)
    (a0 a1 : NumbersAlgebra (Rows.row8Design 1 (by norm_num) (by norm_num))) where
  values : ∀ i,(valueIntervals i).Contains (actualValues leaves a x i)
  periodLo : (periodInterval0).Contains (a0.U a0.old.1)
  periodHi : (periodInterval1).Contains (a1.U a1.old.1)
theorem period_lo_check : periodInterval0.strictNegative=true := by decide +kernel
theorem period_hi_check : periodInterval1.strictPositive=true := by decide +kernel
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row8
