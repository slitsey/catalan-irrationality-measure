module
public import CatalanMeasure.CellCert.RawInts
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.GeometryMatch
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhasePlan
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Shapes

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row14
open SolveAux CoverAux Band Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
-- Generated from row14-ivt.json; source SHA256 b2f88807e3e6c2a8f2e74725377248a30ffd5d499da9c9479883b2a3979fdfa2.
def rationalTape : List ℤ := raw_ints% [18440569,2500000,-1037251527612307683595570394956372235980671299698174281,25000000000000000000000000000000000000000000000000000000,-28146548100279687310001,100000000000000000000000,-368108891126677713737812668742995031386634916213773957,2500000000000000000000000000000000000000000000000000000,-736121739638206197968117251179077729116824686061416841,5000000000000000000000000000000000000000000000000000000,7728704259099042031174471391171301417732654412135791043,10000000000000000000000000000000000000000000000000000000,8098349913278281819626472889325635865617628997833978647,10000000000000000000000000000000000000000000000000000000,-2802863361065342937888143549668516659378937487924060473,10000000000000000000000000000000000000000000000000000000,3801750986650192260764221596275173529200343161417595139,10000000000000000000000000000000000000000000000000000000,-1037251527612307683595520394956372235980671299698174281,25000000000000000000000000000000000000000000000000000000,-28146548100279687309999,100000000000000000000000,-368108891126677713737762668742995031386634916213773957,2500000000000000000000000000000000000000000000000000000,-736121739638206197968017251179077729116824686061416841,5000000000000000000000000000000000000000000000000000000,8098349913278281819626672889325635865617628997833978647,10000000000000000000000000000000000000000000000000000000,-2802863361065342937887943549668516659378937487924060473,10000000000000000000000000000000000000000000000000000000,3801750986650192260764421596275173529200343161417595139,10000000000000000000000000000000000000000000000000000000,-130392793,882846681,-145801876,990273465,-52051103,577064175,224131367,579997266,92024584,116287697,575808610,636310617,-96053218271690295025632696681,400000000000000000000000000000,40000001,2000000000000000000000000000000,-2313050836306018643729764970657,2000000000000000000000000000000,20000001,2000000000000000000000000000000,-1645673267060993563686758104699,400000000000000000000000000000,1,2000000000000000000000000000000,-12543793076284153401240365542253,2000000000000000000000000000000,-8231191608135737366095820137607,2000000000000000000000000000000,-167739646471192209410569667733,1000000000000000000000000000000,-20967455808898310038172743309,125000000000000000000000000000,-33547574782871193464584745627,200000000000000000000000000000,-167737873914351184806965344989,1000000000000000000000000000000,-126319523672075393077788726371,1000000000000000000000000000000,-15789940459009039812466932949,125000000000000000000000000000,-3670981819812310027725802013,40000000000000000000000000000,-45887272747651757477784627653,500000000000000000000000000000,558312590815156963306953764211,250000000000000000000000000000,2233250363260632711549519184521,1000000000000000000000000000000,3060083669220467009812161497697,1000000000000000000000000000000,612016733844094088108592723017,200000000000000000000000000000,4739159772043859885775746031,2000000000000000000000000000,296197485752742053465382035279,125000000000000000000000000000,43763811474172490064406976203,12500000000000000000000000000,109409528685431435907166170903,31250000000000000000000000000,184405688555988151305901875883,50000000000000000000000000000,3688113771119769415646778148267,1000000000000000000000000000000,404658724048930033658351548663,125000000000000000000000000000,3237269792391446658795135215147,1000000000000000000000000000000,1109175887460849143833011731,320000000000000000000000000,346617464831516195641116973689,100000000000000000000000000000,-1260492591293076401117673166239,1000000000000000000000000000000,-7878077645309601360897052481,6250000000000000000000000000,1570795816277412058654861150159,500000000000000000000000000000,3141593674624771397405234416733,1000000000000000000000000000000,425262560008562093320432461941,200000000000000000000000000000,1063157338530308564717223370371,500000000000000000000000000000,35943943327,10000000000,1,1000000000000,-50508553,1000000000000000000000000000000,-1262713,25000000000000000000000000000,1262713,25000000000000000000000000000,50508553,1000000000000000000000000000000]
def rat (i : ℕ) : ℚ := (rationalTape.getD (2*i) 0 : ℚ)/(rationalTape.getD (2*i+1) 1 : ℚ)
def geometry : GeometryFormat where
  heads := [(0,1),((-7/211),1),((-4/27),1)]
  e := (241/213)
  oldBand := true
  openedProbe := true
  selectedRight := false
  halfOrder := 2
  halfOrder_pos := by decide
  rho := (rat 0)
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
def boxLo : Fin n → ℚ := ![(rat 1),(rat 2),(rat 3),(rat 4),(rat 5),(rat 6),(rat 7),(rat 8)]
def boxHi : Fin n → ℚ := ![(rat 9),(rat 10),(rat 11),(rat 12),(rat 5),(rat 13),(rat 14),(rat 15)]
def parameterLo : ℚ := (rat 1)
def parameterHi : ℚ := (rat 9)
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
def cuts : List (Scalar n) := [.const (-4/27),.param 2,.param 3,.const (-7/211),.const 0,.param 4,.param 5,.const 1,.const (241/213)]
def traceSamples : List Signs.TraceSample := [⟨(-31/27),.beforeProbe,[true,true,true,true]⟩,⟨(rat 16),.beforeProbe,[true,true,true,true]⟩,⟨(rat 17),.oldBand,[false,true,true,true]⟩,⟨(rat 18),.beforeProbe,[false,false,true,true]⟩,⟨(-7/422),.beforeProbe,[false,false,true,true]⟩,⟨(rat 19),.beforeProbe,[false,false,true,true]⟩,⟨(rat 20),.probeBand,[false,false,false,true]⟩,⟨(rat 21),.afterProbe,[false,false,false,false]⟩,⟨(227/213),.afterProbe,[false,false,false,false]⟩,⟨(454/213),.afterProbe,[false,false,false,false]⟩]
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
def phaseTaylor : List Row2.Value.Ball := [⟨(rat 22),(rat 23)⟩,⟨(rat 24),(rat 25)⟩,⟨(rat 26),(rat 27)⟩,⟨(rat 28),(rat 27)⟩,⟨(rat 29),(rat 27)⟩,⟨-1,0⟩]
def phasePlan : Phase.Plan 7 where
  events := ![.charge 2 true,.band (0) false false 1 true 1 1 false false true false,.charge 2 true,.charge 4 true,.band (2) false true 2 true 2 2 false false false false,.charge 1 false,.charge 1 false]
  labels := ![-2,0,-2,0,4,4,3,2]
  baselines := ![1,1,1,1,2,2,(3/2),1]
  left := ![true,true,false,false,false,false,false,false]
  taylorBoxes := phaseTaylor
theorem phase_plan_check : phasePlan.check=true := by decide +kernel
def leaves : List (ValueLeaf n) := [.V (.param 2),.V (.const (-4/27)),.V (.const (-7/211)),.V (.const 0),.V (.param 4),.V (.const 1),.V (.param 5),.V (.const (241/213)),.reW (.param 4),.imW (.param 4),.imW (.param 5),.imW (.param 2),.imPhaseInf,.L]
instance : NeZero leaves.length := ⟨by decide +kernel⟩
def valueIntervals : Fin leaves.length → RatInterval := ![⟨(rat 30),(rat 31)⟩,⟨(rat 32),(rat 33)⟩,⟨(rat 34),(rat 35)⟩,⟨(rat 36),(rat 37)⟩,⟨(rat 38),(rat 39)⟩,⟨(rat 40),(rat 41)⟩,⟨(rat 42),(rat 43)⟩,⟨(rat 44),(rat 45)⟩,⟨(rat 46),(rat 47)⟩,⟨(rat 48),(rat 49)⟩,⟨(rat 50),(rat 51)⟩,⟨(rat 52),(rat 53)⟩,⟨(rat 54),(rat 55)⟩,⟨(rat 56),(rat 57)⟩]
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
def rate : ℚ := (rat 58)
def rho : ℚ := (rat 0)
def loss : ℚ := (rat 59)
theorem values_check : values.check rho loss boxLo boxHi valueIntervals piInterval=true := by decide +kernel
def periodInterval0 : RatInterval := ⟨(rat 60),(rat 61)⟩
def periodInterval1 : RatInterval := ⟨(rat 62),(rat 63)⟩
/-- The emitter asserts no integral evaluation. These fields are filled
by separately checked value and period certificates. -/
structure IntegralEvidence (a : NumbersAlgebra (Rows.row14Design (1/4) (by norm_num))) (x : Fin n → ℝ)
    (a0 a1 : NumbersAlgebra (Rows.row14Design (1/4) (by norm_num))) where
  values : ∀ i,(valueIntervals i).Contains (actualValues leaves a x i)
  periodLo : (periodInterval0).Contains (a0.U a0.old.1)
  periodHi : (periodInterval1).Contains (a1.U a1.old.1)
theorem period_lo_check : periodInterval0.strictNegative=true := by decide +kernel
theorem period_hi_check : periodInterval1.strictPositive=true := by decide +kernel
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row14
