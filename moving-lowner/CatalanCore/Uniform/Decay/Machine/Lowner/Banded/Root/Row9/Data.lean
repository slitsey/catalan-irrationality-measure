module
public import CatalanMeasure.CellCert.RawInts
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.GeometryMatch
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhasePlan
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Shapes

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row9
open SolveAux CoverAux Band Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
-- Generated from row9-ivt.json; source SHA256 8cd30a4313bafd6f1e9aa62d8f01b3879f85a47c44978c487e93a2d7c44dcb92.
def rationalTape : List ℤ := raw_ints% [18444009,78125,-5,-2835451051524836505601,2384185791015625,-22,-378319801992876808942044833604344113123824492509173493,277555756156289135105907917022705078125,-53,7611018067175643975855596071749591784234864058048406453,277555756156289135105907917022705078125,-55,8167872194661363408471424229725746056868099081877036937,277555756156289135105907917022705078125,-55,-1425708745385931117547658542699135139681765278857654173,277555756156289135105907917022705078125,-54,3805391431389159946611921108389696994240899722063260109,277555756156289135105907917022705078125,-55,-2835451051524836505599,2384185791015625,-22,-378319801992876808941794833604344113123824492509173493,277555756156289135105907917022705078125,-53,8167872194661363408473424229725746056868099081877036937,277555756156289135105907917022705078125,-55,-1425708745385931117546658542699135139681765278857654173,277555756156289135105907917022705078125,-54,3805391431389159946613921108389696994240899722063260109,277555756156289135105907917022705078125,-55,-546282887,118620177,-2,-43419645,873816017,1,9767093,205325341,3,685865591,434672895,-1,12013909,846428429,6,-424127622815752592970380607777,931322574615478515625,-31,200000003,931322574615478515625,-31,-1685298801808963887687839321489,931322574615478515625,-31,1,931322574615478515625,-31,-5794917921172101774108463071673,931322574615478515625,-31,-5966656531873923178271004357961,931322574615478515625,-31,-8404001365774844299551065801,186264514923095703125,-28,-84040013657732719053528777727,931322574615478515625,-29,-66808328045058813355025436399,931322574615478515625,-29,-66808328045053586050813343531,931322574615478515625,-29,-21359114326282664628316391743,931322574615478515625,-28,-4271822865255046322091353881,186264514923095703125,-28,551846921662400381451221244759,931322574615478515625,-28,1103693843324815423253950694863,931322574615478515625,-29,3078022127735836785808724024271,931322574615478515625,-30,769505531933970293630429017221,931322574615478515625,-28,2412800137408562831493514852909,931322574615478515625,-30,2412800137408605403699468413621,931322574615478515625,-30,3508582906671401443978314665213,931322574615478515625,-30,1754291453335718108068286548243,931322574615478515625,-29,3688801799610166026265840221423,931322574615478515625,-30,3688801799610197109368754642953,931322574615478515625,-30,1594473891891273652346042083921,931322574615478515625,-29,3188947783782578387793760649333,931322574615478515625,-30,441406613881241003778971841571,931322574615478515625,-27,706250582209988003009380809133,186264514923095703125,-30,-158349199661248927954878218443,931322574615478515625,-27,-633396769754572750353479185389,931322574615478515625,-29,3141592115067464312303614949203,931322574615478515625,-30,157079659605606108228892898591,186264514923095703125,-28,1064452254082412481972832386061,931322574615478515625,-29,4257810903135901936277451533,7450580596923828125,-28,90167211,390625,-6,1,9765625,-10,-66139861,931322574615478515625,-28,-66139831,931322574615478515625,-28,66139831,931322574615478515625,-28,66139861,931322574615478515625,-28]
def rat (i : ℕ) : ℚ := (rationalTape.getD (3*i) 0 : ℚ)/(rationalTape.getD (3*i+1) 1 : ℚ)*(2:ℚ)^(rationalTape.getD (3*i+2) 0)
def geometry : GeometryFormat where
  heads := [(0,1),((-12/253),1)]
  e := (44/39)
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
def cuts : List (Scalar n) := [.param 1,.const (-12/253),.const 0,.param 2,.param 3,.const 1,.const (44/39)]
def traceSamples : List Signs.TraceSample := [⟨(rat 12),.beforeProbe,[true,true]⟩,⟨(rat 13),.beforeProbe,[true,true]⟩,⟨(-6/253),.beforeProbe,[true,true]⟩,⟨(rat 14),.beforeProbe,[true,true]⟩,⟨(rat 15),.probeBand,[false,true]⟩,⟨(rat 16),.afterProbe,[false,false]⟩,⟨(83/78),.afterProbe,[false,false]⟩,⟨(83/39),.afterProbe,[false,false]⟩]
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
def leaves : List (ValueLeaf n) := [.V (.param 1),.V (.const (-12/253)),.V (.const 0),.V (.param 2),.V (.const 1),.V (.param 3),.V (.const (44/39)),.reW (.param 2),.imW (.param 2),.imW (.param 3),.imW (.param 1),.imPhaseInf,.L]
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
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row9
