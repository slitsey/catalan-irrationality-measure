module

import all CatalanCore.Uniform.Content.Machine.SparseCompilerCore
import all CatalanCore.Uniform.Content.Machine.SparseCompilerCoreCorrectness
import all CatalanCore.Uniform.Content.Machine.SparseChartCorrectness

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity
namespace GExpr.PivotDispatch

/- Keys contain native normalized operand values, not source occurrence IDs.
   Rational coefficient evaluation is confined to this header-construction step.
   Physical offsets do not occur in contAt and are irrelevant to head keys. -/
private structure AffineKey where
  reciprocal : Bool
  interceptNum : ℤ
  interceptDen : ℕ
  slopeNum : ℤ
  slopeDen : ℕ
  deriving BEq, ReflBEq, LawfulBEq, Repr

private structure AffineOperand where
  key : AffineKey
  intercept : ℚ
  slope : ℚ
  deriving Repr

private def AffineOperand.make (reciprocal : Bool) (a b : ℚ) : AffineOperand :=
  { key := ⟨if b=0 then false else reciprocal,a.num,a.den,b.num,b.den⟩
    intercept := a
    slope := b }

private def readAffine? (a : Affine) : Option AffineOperand := do
  let c ← GExpr.SparseCompile.closedCoeff? a.intercept
  let d ← GExpr.SparseCompile.closedCoeff? a.slope
  let reciprocal := match a.coord with | .physical => false | .reciprocal => true
  pure (AffineOperand.make reciprocal c d)

private def AffineOperand.affine (a : AffineOperand) : Affine :=
  ⟨if a.key.reciprocal then .reciprocal else .physical,
    ⟨a.intercept,.constant 1⟩,⟨a.slope,.constant 1⟩,⟨0,.constant 1⟩⟩

private structure FloorField where
  index : ℕ
  operand : AffineOperand
  deriving Repr

private structure FloorPool where
  fields : List FloorField := []
  next : ℕ := 0
  denominator : ℕ := 1
  denPositive : 0<denominator
  indexed : fields.map (fun f => f.index)=List.range next
  deriving Repr

private def FloorPool.empty : FloorPool := {denPositive := by decide, indexed := rfl}

/- This lookup is structural over the actual operand table and runs only while
   constructing keys. No lookup or prefix scan belongs in a band/gain loop. -/
private def findFloor? (key : AffineKey) : List FloorField → Option ℕ
  | [] => none
  | f::fs => if f.operand.key==key then some f.index else findFloor? key fs

private def internFloor (a : AffineOperand) (pool : FloorPool) : ℕ × FloorPool :=
  match findFloor? a.key pool.fields with
  | some i => (i,pool)
  | none => (pool.next,
      {pool with
        fields := pool.fields ++ [⟨pool.next,a⟩]
        next := pool.next+1
        indexed := by
          simp only [List.map_append,List.map_cons,List.map_nil,pool.indexed,List.range_succ]})

/- A caller freezes the completed List once; all subsequent use is indexed.
   Array traversal is deliberately absent. -/
private def FloorPool.freeze (pool : FloorPool) : Array FloorField := pool.fields.toArray

private def floorField? (fields : Array FloorField) (i : ℕ) : Option FloorField := fields[i]?

private def AffineOperand.Coherent (a : AffineOperand) : Prop :=
  a.key.interceptNum=a.intercept.num ∧ a.key.interceptDen=a.intercept.den ∧
    a.key.slopeNum=a.slope.num ∧ a.key.slopeDen=a.slope.den

private theorem AffineOperand.make_coherent (reciprocal : Bool) (a b : ℚ) :
    (AffineOperand.make reciprocal a b).Coherent := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem AffineOperand.affine_eq_of_key (a b : AffineOperand)
    (ha : a.Coherent) (hb : b.Coherent) (hkey : a.key=b.key) : a.affine=b.affine := by
  have hc : a.intercept=b.intercept := Rat.ext
    (ha.1.symm.trans ((congrArg AffineKey.interceptNum hkey).trans hb.1))
    (ha.2.1.symm.trans ((congrArg AffineKey.interceptDen hkey).trans hb.2.1))
  have hd : a.slope=b.slope := Rat.ext
    (ha.2.2.1.symm.trans ((congrArg AffineKey.slopeNum hkey).trans hb.2.2.1))
    (ha.2.2.2.symm.trans ((congrArg AffineKey.slopeDen hkey).trans hb.2.2.2))
  simp only [AffineOperand.affine,hkey,hc,hd]

private def FloorPool.Coherent (pool : FloorPool) : Prop :=
  ∀ f ∈ pool.fields, f.operand.Coherent

private theorem findFloor?_sound (a : AffineOperand) (ha : a.Coherent)
    (fs : List FloorField) (hf : ∀ f ∈ fs, f.operand.Coherent)
    (i : ℕ) (h : findFloor? a.key fs=some i) :
    ∃ f ∈ fs, f.index=i ∧ f.operand.affine=a.affine := by
  induction fs with
  | nil => simp [findFloor?] at h
  | cons f fs ih =>
      simp only [findFloor?] at h
      split at h
      · rename_i hk
        have hi := Option.some.inj h
        exact ⟨f,List.mem_cons_self,hi,
          AffineOperand.affine_eq_of_key f.operand a (hf f List.mem_cons_self) ha (eq_of_beq hk)⟩
      · obtain ⟨g,hg,hgi,hga⟩ := ih (fun g hg => hf g (List.mem_cons_of_mem f hg)) h
        exact ⟨g,List.mem_cons_of_mem f hg,hgi,hga⟩

private theorem internFloor_coherent (a : AffineOperand) (ha : a.Coherent)
    (pool : FloorPool) (hp : pool.Coherent) : (internFloor a pool).2.Coherent := by
  unfold internFloor
  split
  · exact hp
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hp f hf
    · simp only [List.mem_singleton] at hf
      subst f
      exact ha

private theorem internFloor_preserves (a : AffineOperand) (pool : FloorPool) :
    ∀ f ∈ pool.fields, f ∈ (internFloor a pool).2.fields := by
  unfold internFloor
  split
  · exact fun _ h => h
  · exact fun _ h => List.mem_append_left _ h

private theorem internFloor_field (a : AffineOperand) (ha : a.Coherent)
    (pool : FloorPool) (hp : pool.Coherent) :
    ∃ f ∈ (internFloor a pool).2.fields,
      f.index=(internFloor a pool).1 ∧ f.operand.affine=a.affine := by
  cases h : findFloor? a.key pool.fields with
  | some i =>
      obtain ⟨f,hf,hi,he⟩ := findFloor?_sound a ha pool.fields hp i h
      exact ⟨f,by simpa only [internFloor,h] using hf,by simpa only [internFloor,h] using hi,he⟩
  | none =>
      refine ⟨⟨pool.next,a⟩,?_,?_,rfl⟩
      · simp only [internFloor,h]
        exact List.mem_append_right _ List.mem_cons_self
      · simp only [internFloor,h]

private def FloorPool.Ready (pool : FloorPool) (values : ℕ → ℤ)
    (env : List ℤ) (x : ℝ) : Prop :=
  ∀ f ∈ pool.fields, values f.index=⌊f.operand.affine.cont env x⌋

private theorem internFloor_value (a : AffineOperand) (ha : a.Coherent)
    (pool : FloorPool) (hp : pool.Coherent) (values : ℕ → ℤ)
    (env : List ℤ) (x : ℝ) (hr : (internFloor a pool).2.Ready values env x) :
    values (internFloor a pool).1=⌊a.affine.cont env x⌋ := by
  obtain ⟨f,hf,hi,he⟩ := internFloor_field a ha pool hp
  have hv := hr f hf
  simpa only [hi,he] using hv

/- The source's live singleton environments use at most the three de Bruijn
   positions j/T/K (or the corresponding scalar positions). Unsupported source
   positions are rejected; this is a grammar, not a capped search. -/
private structure IndexForm where
  constant : ℤ
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  deriving BEq, ReflBEq, LawfulBEq, Repr

private def IndexForm.eval (p : IndexForm) (env : List ℤ) : ℤ :=
  p.constant+p.c0*env[0]?.getD 0+p.c1*env[1]?.getD 0+p.c2*env[2]?.getD 0

private def IndexForm.add (p q : IndexForm) : IndexForm :=
  ⟨p.constant+q.constant,p.c0+q.c0,p.c1+q.c1,p.c2+q.c2⟩

private def IndexForm.scale (z : ℤ) (p : IndexForm) : IndexForm :=
  ⟨z*p.constant,z*p.c0,z*p.c1,z*p.c2⟩

private def IndexForm.constant? (p : IndexForm) : Option ℤ :=
  if p.c0=0 ∧ p.c1=0 ∧ p.c2=0 then some p.constant else none

private def readIndex? : ICoeff → Option IndexForm
  | .constant z => some ⟨z,0,0,0⟩
  | .index 0 => some ⟨0,1,0,0⟩
  | .index 1 => some ⟨0,0,1,0⟩
  | .index 2 => some ⟨0,0,0,1⟩
  | .index _ => none
  | .add a b => do
      let p ← readIndex? a
      let q ← readIndex? b
      pure (p.add q)
  | .mul a b => do
      let p ← readIndex? a
      let q ← readIndex? b
      match p.constant? with
      | some z => pure (q.scale z)
      | none => match q.constant? with
        | some z => pure (p.scale z)
        | none => none

private theorem IndexForm.eval_add (p q : IndexForm) (env : List ℤ) :
    (p.add q).eval env=p.eval env+q.eval env := by
  simp only [IndexForm.eval,IndexForm.add]
  ring

private theorem IndexForm.eval_scale (z : ℤ) (p : IndexForm) (env : List ℤ) :
    (p.scale z).eval env=z*p.eval env := by
  simp only [IndexForm.eval,IndexForm.scale]
  ring

private theorem IndexForm.constant?_sound (p : IndexForm) (z : ℤ)
    (h : p.constant?=some z) (env : List ℤ) : p.eval env=z := by
  unfold IndexForm.constant? at h
  split at h
  · rename_i hp
    have hz : p.constant=z := Option.some.inj h
    simp only [IndexForm.eval,hp.1,hp.2.1,hp.2.2,zero_mul,add_zero,hz]
  · contradiction

private theorem readAffine?_sound (a : Affine) (p : AffineOperand)
    (h : readAffine? a=some p) (env : List ℤ) (x : ℝ) :
    a.cont env x=p.affine.cont env x := by
  cases hc : GExpr.SparseCompile.closedCoeff? a.intercept with
  | none => simp [readAffine?,hc] at h
  | some c =>
    cases hd : GExpr.SparseCompile.closedCoeff? a.slope with
    | none => simp [readAffine?,hc,hd] at h
    | some d =>
      have hp : AffineOperand.make (match a.coord with | .physical => false | .reciprocal => true) c d=p := by
        simpa [readAffine?,hc,hd] using h
      subst p
      have hce := GExpr.SparseCompile.closedCoeff_eq a.intercept env hc
      have hde := GExpr.SparseCompile.closedCoeff_eq a.slope env hd
      unfold Affine.cont
      rw [hce,hde]
      cases ha : a.coord <;> by_cases hz : d=0 <;>
        simp [AffineOperand.affine,AffineOperand.make,hz,Coeff.eval,ICoeff.eval]

private theorem readAffine?_coherent (a : Affine) (p : AffineOperand)
    (h : readAffine? a=some p) : p.Coherent := by
  cases hc : GExpr.SparseCompile.closedCoeff? a.intercept with
  | none => simp [readAffine?,hc] at h
  | some c =>
      cases hd : GExpr.SparseCompile.closedCoeff? a.slope with
      | none => simp [readAffine?,hc,hd] at h
      | some d =>
          have hp : AffineOperand.make (match a.coord with | .physical => false | .reciprocal => true) c d=p := by
            simpa [readAffine?,hc,hd] using h
          subst p
          exact AffineOperand.make_coherent _ _ _

private theorem readIndex?_sound (c : ICoeff) (p : IndexForm)
    (h : readIndex? c=some p) (env : List ℤ) : c.eval env=p.eval env := by
  induction c generalizing p with
  | constant z =>
      simp only [readIndex?,Option.some.injEq] at h
      subst p
      simp [ICoeff.eval,IndexForm.eval]
  | index n =>
      cases n with
      | zero =>
          simp only [readIndex?,Option.some.injEq] at h
          subst p
          simp [ICoeff.eval,IndexForm.eval]
      | succ n =>
          cases n with
          | zero =>
              change some (⟨0,0,1,0⟩ : IndexForm)=some p at h
              have h := Option.some.inj h
              subst p
              simp [ICoeff.eval,IndexForm.eval]
          | succ n =>
              cases n with
              | zero =>
                  change some (⟨0,0,0,1⟩ : IndexForm)=some p at h
                  have h := Option.some.inj h
                  subst p
                  simp [ICoeff.eval,IndexForm.eval]
              | succ n => simp [readIndex?] at h
  | add a b ha hb =>
      cases hpa : readIndex? a with
      | none => simp [readIndex?,hpa] at h
      | some pa =>
          cases hpb : readIndex? b with
          | none => simp [readIndex?,hpa,hpb] at h
          | some pb =>
              have hp : pa.add pb=p := by simpa [readIndex?,hpa,hpb] using h
              subst p
              rw [ICoeff.eval,ha pa hpa,hb pb hpb,IndexForm.eval_add]
  | mul a b ha hb =>
      cases hpa : readIndex? a with
      | none => simp [readIndex?,hpa] at h
      | some pa =>
          cases hpb : readIndex? b with
          | none => simp [readIndex?,hpa,hpb] at h
          | some pb =>
              cases hca : pa.constant? with
              | some z =>
                  have hp : pb.scale z=p := by simpa [readIndex?,hpa,hpb,hca] using h
                  subst p
                  rw [ICoeff.eval,ha pa hpa,hb pb hpb,IndexForm.eval_scale,
                    IndexForm.constant?_sound pa z hca env]
              | none =>
                  cases hcb : pb.constant? with
                  | none => simp [readIndex?,hpa,hpb,hca,hcb] at h
                  | some z =>
                      have hp : pa.scale z=p := by simpa [readIndex?,hpa,hpb,hca,hcb] using h
                      subst p
                      rw [ICoeff.eval,ha pa hpa,hb pb hpb,IndexForm.eval_scale,
                        IndexForm.constant?_sound pb z hcb env,mul_comm]

/- Rational factors are split once in the header. The band evaluator reads the
   denominator and evaluates only the integer numerator form. -/
private structure NativeCoeff where
  denominator : ℕ
  numerator : IndexForm
  positive : 0<denominator
  deriving Repr

private def NativeCoeff.make (factor : ℚ) (p : IndexForm) : NativeCoeff :=
  ⟨factor.den,p.scale factor.num,factor.den_pos⟩

private def NativeCoeff.value (c : NativeCoeff) (env : List ℤ) : ℚ :=
  (c.numerator.eval env : ℚ)/(c.denominator : ℚ)

private def readCoeff? (c : Coeff) : Option NativeCoeff := do
  let p ← readIndex? c.index
  pure (NativeCoeff.make c.factor p)

private theorem NativeCoeff.make_value (factor : ℚ) (p : IndexForm) (env : List ℤ) :
    (NativeCoeff.make factor p).value env=factor*(p.eval env : ℚ) := by
  simp only [NativeCoeff.make,NativeCoeff.value,IndexForm.eval_scale,Int.cast_mul]
  rw [mul_div_right_comm,Rat.num_div_den]

private theorem readCoeff?_sound (c : Coeff) (p : NativeCoeff)
    (h : readCoeff? c=some p) (env : List ℤ) : c.eval env=p.value env := by
  cases hi : readIndex? c.index with
  | none => simp [readCoeff?,hi] at h
  | some i =>
      have hp : NativeCoeff.make c.factor i=p := by simpa [readCoeff?,hi] using h
      subst p
      rw [NativeCoeff.make_value,Coeff.eval,readIndex?_sound c.index i hi env]

private structure NativeForm where
  intercept : NativeCoeff
  slope : NativeCoeff
  deriving Repr

private def FloorPool.includeCoeff (pool : FloorPool) (c : NativeCoeff) : FloorPool :=
  {pool with
    denominator := Nat.lcm pool.denominator c.denominator
    denPositive := Nat.lcm_pos pool.denPositive c.positive}

private def FloorPool.includeForm (pool : FloorPool) (f : NativeForm) : FloorPool :=
  (pool.includeCoeff f.intercept).includeCoeff f.slope

private def NativeForm.payload (f : NativeForm) (env : List ℤ) : Form :=
  ⟨f.intercept.value env,f.slope.value env⟩

private def readForm? (a b : Coeff) : Option NativeForm := do
  let c ← readCoeff? a
  let d ← readCoeff? b
  pure ⟨c,d⟩

private theorem readForm?_sound (a b : Coeff) (f : NativeForm)
    (h : readForm? a b=some f) (env : List ℤ) :
    f.payload env=⟨a.eval env,b.eval env⟩ := by
  cases hc : readCoeff? a with
  | none => simp [readForm?,hc] at h
  | some c =>
      cases hd : readCoeff? b with
      | none => simp [readForm?,hc,hd] at h
      | some d =>
          have hf : (⟨c,d⟩ : NativeForm)=f := by simpa [readForm?,hc,hd] using h
          subst f
          simp only [NativeForm.payload,← readCoeff?_sound a c hc env,
            ← readCoeff?_sound b d hd env]

/- Integer programs refer to shared floor fields. Neither a source floor nor a
   rational coefficient is evaluated by this integer instruction interpreter. -/
private inductive IProgram where
  | coefficient (c : IndexForm)
  | field (i : ℕ)
  | add (a b : IProgram)
  | neg (a : IProgram)
  | mul (a b : IProgram)
  | mod (a : IProgram) (modulus : ℕ)
  deriving BEq, ReflBEq, LawfulBEq, Repr

private def IProgram.eval (env : List ℤ) (fields : ℕ → ℤ) : IProgram → ℤ
  | .coefficient c => c.eval env
  | .field i => fields i
  | .add a b => a.eval env fields+b.eval env fields
  | .neg a => -a.eval env fields
  | .mul a b => a.eval env fields*b.eval env fields
  | .mod a m => a.eval env fields % (m : ℤ)

private def lowerInteger? : IExpr → FloorPool → Option (IProgram × FloorPool)
  | .coefficient c, pool => do
      let p ← readIndex? c
      pure (.coefficient p,pool)
  | .floor a, pool => do
      let p ← readAffine? a
      let (i,pool') := internFloor p pool
      pure (.field i,pool')
  | .add a b, pool => do
      let (p,pool') ← lowerInteger? a pool
      let (q,pool'') ← lowerInteger? b pool'
      pure (.add p q,pool'')
  | .neg a, pool => do
      let (p,pool') ← lowerInteger? a pool
      pure (.neg p,pool')
  | .mul a b, pool => do
      let (p,pool') ← lowerInteger? a pool
      let (q,pool'') ← lowerInteger? b pool'
      pure (.mul p q,pool'')
  | .mod a m, pool => do
      let (p,pool') ← lowerInteger? a pool
      pure (.mod p m,pool')

private def FloorPool.Extends (pool larger : FloorPool) : Prop :=
  ∀ f ∈ pool.fields, f ∈ larger.fields

private theorem FloorPool.ready_of_extends (pool larger : FloorPool)
    (h : pool.Extends larger) (values : ℕ → ℤ) (env : List ℤ) (x : ℝ)
    (hr : larger.Ready values env x) : pool.Ready values env x :=
  fun f hf => hr f (h f hf)

private theorem lowerInteger?_correct (E : IExpr) (pool : FloorPool)
    (p : IProgram) (out : FloorPool) (h : lowerInteger? E pool=some (p,out))
    (hp : pool.Coherent) : out.Coherent ∧ pool.Extends out ∧
      ∀ (values : ℕ → ℤ) (env : List ℤ) (x : ℝ), out.Ready values env x →
        E.cont env x=p.eval env values := by
  induction E generalizing pool p out with
  | coefficient c =>
      cases hc : readIndex? c with
      | none => simp [lowerInteger?,hc] at h
      | some c' =>
          have he : (IProgram.coefficient c',pool)=(p,out) := by
            simpa [lowerInteger?,hc] using h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          exact ⟨hp,fun _ h => h,fun _ env _ _ => readIndex?_sound c c' hc env⟩
  | floor a =>
      cases hc : readAffine? a with
      | none => simp [lowerInteger?,hc] at h
      | some c =>
          have he : (IProgram.field (internFloor c pool).1,(internFloor c pool).2)=(p,out) := by
            simpa [lowerInteger?,hc] using h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          have hcc := readAffine?_coherent a c hc
          refine ⟨internFloor_coherent c hcc pool hp,internFloor_preserves c pool,?_⟩
          intro values env x hv
          change ⌊a.cont env x⌋=values (internFloor c pool).1
          rw [readAffine?_sound a c hc env x]
          exact (internFloor_value c hcc pool hp values env x hv).symm
  | add a b ha hb =>
      cases hpa : lowerInteger? a pool with
      | none => simp [lowerInteger?,hpa] at h
      | some pa =>
          rcases pa with ⟨pa,mid⟩
          cases hpb : lowerInteger? b mid with
          | none => simp [lowerInteger?,hpa,hpb] at h
          | some pb =>
              rcases pb with ⟨pb,last⟩
              have he : (IProgram.add pa pb,last)=(p,out) := by
                simpa [lowerInteger?,hpa,hpb] using h
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
              obtain ⟨hm,hea,hva⟩ := ha pool pa mid hpa hp
              obtain ⟨hl,heb,hvb⟩ := hb mid pb last hpb hm
              refine ⟨hl,fun f hf => heb f (hea f hf),?_⟩
              intro values env x hv
              exact congrArg₂ (·+·) (hva values env x (mid.ready_of_extends last heb values env x hv))
                (hvb values env x hv)
  | neg a ha =>
      cases hpa : lowerInteger? a pool with
      | none => simp [lowerInteger?,hpa] at h
      | some pa =>
          rcases pa with ⟨pa,last⟩
          have he : (IProgram.neg pa,last)=(p,out) := by simpa [lowerInteger?,hpa] using h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          obtain ⟨hl,he,hv⟩ := ha pool pa last hpa hp
          exact ⟨hl,he,fun values env x h => congrArg Neg.neg (hv values env x h)⟩
  | mul a b ha hb =>
      cases hpa : lowerInteger? a pool with
      | none => simp [lowerInteger?,hpa] at h
      | some pa =>
          rcases pa with ⟨pa,mid⟩
          cases hpb : lowerInteger? b mid with
          | none => simp [lowerInteger?,hpa,hpb] at h
          | some pb =>
              rcases pb with ⟨pb,last⟩
              have he : (IProgram.mul pa pb,last)=(p,out) := by
                simpa [lowerInteger?,hpa,hpb] using h
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
              obtain ⟨hm,hea,hva⟩ := ha pool pa mid hpa hp
              obtain ⟨hl,heb,hvb⟩ := hb mid pb last hpb hm
              refine ⟨hl,fun f hf => heb f (hea f hf),?_⟩
              intro values env x hv
              exact congrArg₂ (·*·) (hva values env x (mid.ready_of_extends last heb values env x hv))
                (hvb values env x hv)
  | mod a m ha =>
      cases hpa : lowerInteger? a pool with
      | none => simp [lowerInteger?,hpa] at h
      | some pa =>
          rcases pa with ⟨pa,last⟩
          have he : (IProgram.mod pa m,last)=(p,out) := by simpa [lowerInteger?,hpa] using h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          obtain ⟨hl,he,hv⟩ := ha pool pa last hpa hp
          exact ⟨hl,he,fun values env x h => congrArg (· % (m : ℤ)) (hv values env x h)⟩

/- The score header gives all affine fields one denominator. Only integer
   forms are read by the band/gain evaluator; rational payloads are emitted at
   the final chart boundary. -/
private structure IntegerForm where
  intercept : IndexForm
  slope : IndexForm
  deriving Repr

private def NativeCoeff.scaled (D : ℕ) (c : NativeCoeff) : IndexForm :=
  c.numerator.scale (D/c.denominator : ℕ)

private def NativeForm.scaled (D : ℕ) (f : NativeForm) : IntegerForm :=
  ⟨f.intercept.scaled D,f.slope.scaled D⟩

private def IntegerForm.payload (D : ℕ) (f : IntegerForm) (env : List ℤ) : Form :=
  ⟨(f.intercept.eval env : ℚ)/(D : ℚ),(f.slope.eval env : ℚ)/(D : ℚ)⟩

private theorem NativeCoeff.scaled_value (D : ℕ) (hD : 0<D)
    (c : NativeCoeff) (hc : 0<c.denominator) (hd : c.denominator ∣ D) (env : List ℤ) :
    ((c.scaled D).eval env : ℚ)/(D : ℚ)=c.value env := by
  have hm : ((D/c.denominator : ℕ):ℚ)*(c.denominator:ℚ)=(D:ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hDn : (D:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have hcn : (c.denominator:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hc)
  simp only [NativeCoeff.scaled,IndexForm.eval_scale,Int.cast_mul,Int.cast_natCast,NativeCoeff.value]
  apply (div_eq_div_iff hDn hcn).mpr
  calc
    _ = (c.numerator.eval env : ℚ)*(((D/c.denominator : ℕ):ℚ)*(c.denominator:ℚ)) := by ring
    _ = _ := by rw [hm]

private theorem NativeForm.scaled_payload (D : ℕ) (hD : 0<D) (f : NativeForm)
    (hc : 0<f.intercept.denominator) (hs : 0<f.slope.denominator)
    (hdc : f.intercept.denominator ∣ D) (hds : f.slope.denominator ∣ D) (env : List ℤ) :
    (f.scaled D).payload D env=f.payload env := by
  simp only [NativeForm.scaled,IntegerForm.payload,NativeForm.payload,
    NativeCoeff.scaled_value D hD f.intercept hc hdc env,
    NativeCoeff.scaled_value D hD f.slope hs hds env]

private def IntegerForm.add (a b : IntegerForm) : IntegerForm :=
  ⟨a.intercept.add b.intercept,a.slope.add b.slope⟩

private def IntegerForm.neg (a : IntegerForm) : IntegerForm :=
  ⟨a.intercept.scale (-1),a.slope.scale (-1)⟩

private theorem IntegerForm.add_payload (D : ℕ) (a b : IntegerForm) (env : List ℤ) :
    (a.add b).payload D env=addForms (a.payload D env) (b.payload D env) := by
  simp [IntegerForm.add,IntegerForm.payload,IndexForm.eval_add,addForms,add_div]

private theorem IntegerForm.neg_payload (D : ℕ) (a : IntegerForm) (env : List ℤ) :
    (a.neg).payload D env=scaleForm (-1) (a.payload D env) := by
  simp [IntegerForm.neg,IntegerForm.payload,IndexForm.eval_scale,scaleForm,neg_div]

private structure NativePoint where
  fraction : RootFraction
  positive : 0<fraction.den

private def NativePoint.ofRat (q : ℚ) : NativePoint :=
  ⟨RootFraction.ofRat q,by
    change (0:ℤ)<(q.den:ℤ)
    exact_mod_cast q.den_pos⟩

private def NativePoint.value (p : NativePoint) : ℚ := p.fraction.toRat

private def NativePoint.lt (a b : NativePoint) : Bool := a.fraction.lt b.fraction

private def NativePoint.maximum (a b : NativePoint) : NativePoint := if a.lt b then b else a
private def NativePoint.minimum (a b : NativePoint) : NativePoint := if b.lt a then b else a

private theorem NativePoint.lt_iff (a b : NativePoint) :
    a.lt b=true ↔ a.value<b.value := RootFraction.toRat_lt _ _ a.positive b.positive

private theorem NativePoint.ofRat_value (q : ℚ) : (NativePoint.ofRat q).value=q := by
  simp only [NativePoint.ofRat,NativePoint.value,RootFraction.ofRat,RootFraction.toRat,
    Rat.divInt_eq_div,Int.cast_natCast,Rat.num_div_den]

private theorem NativePoint.maximum_value (a b : NativePoint) :
    (a.maximum b).value=Max.max a.value b.value := by
  unfold NativePoint.maximum
  split
  · rename_i h
    exact (max_eq_right (NativePoint.lt_iff a b |>.mp h).le).symm
  · rename_i h
    exact (max_eq_left (le_of_not_gt (fun hn => h ((NativePoint.lt_iff a b).mpr hn)))).symm

private theorem NativePoint.minimum_value (a b : NativePoint) :
    (a.minimum b).value=Min.min a.value b.value := by
  unfold NativePoint.minimum
  split
  · rename_i h
    exact (min_eq_right (NativePoint.lt_iff b a |>.mp h).le).symm
  · rename_i h
    exact (min_eq_left (le_of_not_gt (fun hn => h ((NativePoint.lt_iff b a).mpr hn)))).symm

private structure NativeRun (α : Type) where
  lower : NativePoint
  upper : NativePoint
  value : α

private def NativeRun.emit {α : Type} (r : NativeRun α) : HeadCompile.Run α :=
  ⟨r.lower.value,r.upper.value,r.value⟩

private def NativeRun.overlap {α β γ : Type} (f : α → β → γ)
    (a : NativeRun α) (b : NativeRun β) : List (NativeRun γ) :=
  let lo := a.lower.maximum b.lower
  let hi := a.upper.minimum b.upper
  if lo.lt hi then [⟨lo,hi,f a.value b.value⟩] else []

private def NativeRun.sweepOne {α β γ : Type} (f : α → β → γ) (a : NativeRun α) :
    List (NativeRun β) → List (NativeRun γ) × List (NativeRun β)
  | [] => ([],[])
  | b::bs =>
      let here := NativeRun.overlap f a b
      if a.upper.lt b.upper then (here,b::bs)
      else if b.upper.lt a.upper then
        let rest := NativeRun.sweepOne f a bs
        (here++rest.1,rest.2)
      else (here,bs)

private def NativeRun.overlay {α β γ : Type} (f : α → β → γ) :
    List (NativeRun α) → List (NativeRun β) → List (NativeRun γ)
  | [], _ => []
  | a::as, bs =>
      let step := NativeRun.sweepOne f a bs
      step.1++NativeRun.overlay f as step.2

private theorem NativeRun.overlap_emit {α β γ : Type} (f : α → β → γ)
    (a : NativeRun α) (b : NativeRun β) :
    (NativeRun.overlap f a b).map NativeRun.emit=HeadCompile.Run.overlap f a.emit b.emit := by
  simp only [NativeRun.overlap,HeadCompile.Run.overlap,NativeRun.emit,
    NativePoint.lt_iff,NativePoint.maximum_value,NativePoint.minimum_value]
  split <;> simp_all only [List.map_cons,List.map_nil,NativeRun.emit,
    NativePoint.maximum_value,NativePoint.minimum_value,ite_true,ite_false]

private theorem NativeRun.sweepOne_emit {α β γ : Type} (f : α → β → γ)
    (a : NativeRun α) (bs : List (NativeRun β)) :
    ((NativeRun.sweepOne f a bs).1.map NativeRun.emit,
      (NativeRun.sweepOne f a bs).2.map NativeRun.emit)=
      HeadCompile.Run.sweepOne f a.emit (bs.map NativeRun.emit) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      have h1 := congrArg Prod.fst ih
      have h2 := congrArg Prod.snd ih
      dsimp only at h1 h2
      by_cases hab : a.upper.value<b.upper.value
      · simp only [NativeRun.sweepOne,HeadCompile.Run.sweepOne,List.map_cons,
          show a.emit.upper=a.upper.value from rfl,show b.emit.upper=b.upper.value from rfl,
          NativePoint.lt_iff,hab,ite_true,NativeRun.overlap_emit]
      · by_cases hba : b.upper.value<a.upper.value
        · have hne : a.upper.value≠b.upper.value := ne_of_gt hba
          simp only [NativeRun.sweepOne,HeadCompile.Run.sweepOne,List.map_cons,
            show a.emit.upper=a.upper.value from rfl,show b.emit.upper=b.upper.value from rfl,
            NativePoint.lt_iff,hab,ite_false,hba,ite_true,hne,List.map_append,
            NativeRun.overlap_emit]
          exact congrArg₂ (fun x y => (HeadCompile.Run.overlap f a.emit b.emit++x,y)) h1 h2
        · have he : a.upper.value=b.upper.value :=
            le_antisymm (le_of_not_gt hba) (le_of_not_gt hab)
          simp only [NativeRun.sweepOne,HeadCompile.Run.sweepOne,List.map_cons,
            show a.emit.upper=a.upper.value from rfl,show b.emit.upper=b.upper.value from rfl,
            NativePoint.lt_iff,he,lt_self_iff_false,ite_false,ite_true,NativeRun.overlap_emit]

private theorem NativeRun.overlay_emit {α β γ : Type} (f : α → β → γ)
    (as : List (NativeRun α)) (bs : List (NativeRun β)) :
    (NativeRun.overlay f as bs).map NativeRun.emit=
      HeadCompile.Run.overlay f (as.map NativeRun.emit) (bs.map NativeRun.emit) := by
  induction as generalizing bs with
  | nil => rfl
  | cons a as ih =>
      have hs := NativeRun.sweepOne_emit f a bs
      have h1 := congrArg Prod.fst hs
      have h2 := congrArg Prod.snd hs
      dsimp only at h1 h2
      simp only [NativeRun.overlay,HeadCompile.Run.overlay,List.map_cons,List.map_append]
      rw [ih,h1,h2]

private def NativePoint.midpoint (a b : NativePoint) : NativePoint :=
  ⟨(a.fraction.add b.fraction).mul ⟨1,2⟩,by
    change 0<(a.fraction.den*b.fraction.den)*2
    exact mul_pos (mul_pos a.positive b.positive) (by omega)⟩

private theorem NativePoint.midpoint_value (a b : NativePoint) :
    (a.midpoint b).value=(a.value+b.value)/2 := by
  change ((a.fraction.add b.fraction).mul ⟨1,2⟩).toRat=(a.value+b.value)/2
  rw [RootFraction.toRat_mul,RootFraction.toRat_add _ _ a.positive.ne' b.positive.ne']
  have hh : (⟨1,2⟩ : RootFraction).toRat=(1/2 : ℚ) := by
    norm_num [RootFraction.toRat,Rat.divInt_eq_div]
  rw [hh]
  change (a.value+b.value)*(1/2)=(a.value+b.value)/2
  ring

private structure FrozenForm where
  intercept : ℤ
  slope : ℤ
  deriving Repr

private def IntegerForm.freeze (f : IntegerForm) (env : List ℤ) : FrozenForm :=
  ⟨f.intercept.eval env,f.slope.eval env⟩

private def FrozenForm.payload (D : ℕ) (f : FrozenForm) : Form :=
  ⟨(f.intercept : ℚ)/(D : ℚ),(f.slope : ℚ)/(D : ℚ)⟩

private def FrozenForm.add (a b : FrozenForm) : FrozenForm :=
  ⟨a.intercept+b.intercept,a.slope+b.slope⟩

private def FrozenForm.neg (a : FrozenForm) : FrozenForm :=
  ⟨-a.intercept,-a.slope⟩

private def FrozenForm.pick (isMin : Bool) (a b : FrozenForm) (x : NativePoint) : FrozenForm :=
  let delta := (a.intercept-b.intercept)*x.fraction.den+(a.slope-b.slope)*x.fraction.num
  if (if isMin then decide (delta≤0) else decide (0≤delta)) then a else b

private theorem FrozenForm.add_payload (D : ℕ) (a b : FrozenForm) :
    (a.add b).payload D=addForms (a.payload D) (b.payload D) := by
  simp [FrozenForm.add,FrozenForm.payload,addForms,add_div]

private theorem FrozenForm.neg_payload (D : ℕ) (a : FrozenForm) :
    a.neg.payload D=scaleForm (-1) (a.payload D) := by
  simp [FrozenForm.neg,FrozenForm.payload,scaleForm,neg_div]

private theorem FrozenForm.le_at (D : ℕ) (hD : 0<D) (a b : FrozenForm) (x : NativePoint) :
    (a.intercept-b.intercept)*x.fraction.den+(a.slope-b.slope)*x.fraction.num≤0 ↔
      HeadCompile.formQ (a.payload D) x.value≤HeadCompile.formQ (b.payload D) x.value := by
  have hd : (0:ℚ)<(D:ℚ) := by exact_mod_cast hD
  have hx : (0:ℚ)<(x.fraction.den:ℚ) := by exact_mod_cast x.positive
  have he (f : FrozenForm) :
      HeadCompile.formQ (f.payload D) x.value=
        ((f.intercept:ℚ)*(x.fraction.den:ℚ)+(f.slope:ℚ)*(x.fraction.num:ℚ))/
          ((D:ℚ)*(x.fraction.den:ℚ)) := by
    simp only [HeadCompile.formQ,FrozenForm.payload,NativePoint.value,
      RootFraction.toRat,Rat.divInt_eq_div]
    field_simp [ne_of_gt hd,ne_of_gt hx]
  rw [he a,he b,div_le_div_iff_of_pos_right (mul_pos hd hx)]
  have hcast :
      ((a.intercept-b.intercept)*x.fraction.den+(a.slope-b.slope)*x.fraction.num≤0 ↔
      (((a.intercept-b.intercept)*x.fraction.den+(a.slope-b.slope)*x.fraction.num : ℤ):ℚ)≤0) := by
    norm_cast
  rw [hcast]
  push_cast
  constructor <;> intro h <;> linarith

private theorem FrozenForm.pick_payload (D : ℕ) (hD : 0<D)
    (isMin : Bool) (a b : FrozenForm) (x : NativePoint) :
    (FrozenForm.pick isMin a b x).payload D=
      HeadCompile.pick isMin (a.payload D) (b.payload D) x.value := by
  cases isMin
  · have he := FrozenForm.le_at D hD b a x
    have hrev : (b.intercept-a.intercept)*x.fraction.den+(b.slope-a.slope)*x.fraction.num≤0 ↔
        0≤(a.intercept-b.intercept)*x.fraction.den+(a.slope-b.slope)*x.fraction.num := by
      constructor <;> intro h <;> linarith
    simp only [FrozenForm.pick,HeadCompile.pick,Bool.false_eq_true,ite_false,
      decide_eq_true_eq,← he,hrev]
    split <;> rfl
  · simp only [FrozenForm.pick,HeadCompile.pick,ite_true,
      decide_eq_true_eq,FrozenForm.le_at D hD a b x]
    split <;> rfl

private def FrozenForm.crossing (a b : FrozenForm) : Option NativePoint :=
  let du := b.intercept-a.intercept
  let dv := a.slope-b.slope
  if hzero : dv=0 then none
  else if hpos : 0<dv then some ⟨⟨du,dv⟩,hpos⟩
  else some ⟨⟨-du,-dv⟩,by
    change 0< -dv
    omega⟩

private theorem FrozenForm.crossing_payload (D : ℕ) (hD : 0<D) (a b : FrozenForm) :
    (FrozenForm.crossing a b).map NativePoint.value=
      HeadCompile.crossing (a.payload D) (b.payload D) := by
  have hDn : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
  have heq : (a.payload D).v=(b.payload D).v ↔ a.slope=b.slope := by
    simp only [FrozenForm.payload,div_left_inj₀ hDn,Int.cast_inj]
  by_cases hz : a.slope-b.slope=0
  · have hs := sub_eq_zero.mp hz
    simp [FrozenForm.crossing,HeadCompile.crossing,heq,hs]
  · have hs : a.slope≠b.slope := sub_ne_zero.mp hz
    have hqn : (a.slope:ℚ)-(b.slope:ℚ)≠0 := by exact_mod_cast hz
    have hratio :
        (((b.intercept:ℚ)/(D:ℚ)-(a.intercept:ℚ)/(D:ℚ))/
          ((a.slope:ℚ)/(D:ℚ)-(b.slope:ℚ)/(D:ℚ)))=
          ((b.intercept:ℚ)-(a.intercept:ℚ))/((a.slope:ℚ)-(b.slope:ℚ)) := by
      field_simp [hDn,hqn]
    simp only [HeadCompile.crossing,heq,ite_eq_right hs,FrozenForm.crossing,dite_eq_right hz]
    split <;>
      simp only [Option.map_some,NativePoint.value,RootFraction.toRat,Rat.divInt_eq_div,
        FrozenForm.payload,Int.cast_neg,neg_div_neg_eq,Int.cast_sub,hratio]

private def NativeRun.map {α β : Type} (f : α → β) (r : NativeRun α) : NativeRun β :=
  ⟨r.lower,r.upper,f r.value⟩

private def NativeRun.single {α : Type} (lo hi : NativePoint) (value : α) : List (NativeRun α) :=
  if lo.lt hi then [⟨lo,hi,value⟩] else []

private theorem NativeRun.single_emit {α : Type} (lo hi : NativePoint) (value : α) :
    (NativeRun.single lo hi value).map NativeRun.emit=HeadCompile.single lo.value hi.value value := by
  simp only [NativeRun.single,HeadCompile.single,NativePoint.lt_iff]
  split <;> rfl

private def FrozenForm.emit (D : ℕ) (r : NativeRun FrozenForm) : HeadCompile.Run Form :=
  HeadCompile.Run.map (FrozenForm.payload D) r.emit

private def FrozenForm.extremumRun (isMin : Bool) (p : NativeRun (FrozenForm × FrozenForm)) :
    List (NativeRun FrozenForm) :=
  let a := p.value.1
  let b := p.value.2
  match FrozenForm.crossing a b with
  | none => NativeRun.single p.lower p.upper (FrozenForm.pick isMin a b (p.lower.midpoint p.upper))
  | some c =>
      if p.lower.lt c && c.lt p.upper then
        [⟨p.lower,c,FrozenForm.pick isMin a b (p.lower.midpoint c)⟩,
         ⟨c,p.upper,FrozenForm.pick isMin a b (c.midpoint p.upper)⟩]
      else NativeRun.single p.lower p.upper (FrozenForm.pick isMin a b (p.lower.midpoint p.upper))

private def FrozenForm.extrema (isMin : Bool) (as bs : List (NativeRun FrozenForm)) :
    List (NativeRun FrozenForm) :=
  (NativeRun.overlay Prod.mk as bs).flatMap (FrozenForm.extremumRun isMin)

private theorem AffineOperand.cont_env (a : AffineOperand) (env env' : List ℤ) (x : ℝ) :
    a.affine.cont env x=a.affine.cont env' x := by
  simp only [Affine.cont,AffineOperand.affine,Coeff.eval,ICoeff.eval]

private theorem FloorPool.ready_env (pool : FloorPool) (values : ℕ → ℤ)
    (env env' : List ℤ) (x : ℝ) (h : pool.Ready values env x) : pool.Ready values env' x := by
  intro f hf
  rw [← AffineOperand.cont_env f.operand env env' x]
  exact h f hf

private inductive GuardProgram where
  | constant (value : Bool)
  | affine (form : NativeForm) (strict : Bool)
  | integer (a b : IProgram) (strict : Bool)
  | and (a b : GuardProgram)
  | or (a b : GuardProgram)
  | not (a : GuardProgram)

private def lowerGuard? : Guard → FloorPool → Option (GuardProgram × FloorPool)
  | .affine a strict, pool => do
      match a.coord with
      | .physical =>
          let form ← readForm? a.intercept a.slope
          pure (.affine form strict,pool.includeForm form)
      | .reciprocal => none
  | .integer a b strict, pool => do
      let (p,pool') ← lowerInteger? a pool
      let (q,pool'') ← lowerInteger? b pool'
      pure (.integer p q strict,pool'')
  | .and a b, pool => do
      let (p,pool') ← lowerGuard? a pool
      let (q,pool'') ← lowerGuard? b pool'
      pure (.and p q,pool'')
  | .or a b, pool => do
      let (p,pool') ← lowerGuard? a pool
      let (q,pool'') ← lowerGuard? b pool'
      pure (.or p q,pool'')
  | .not a, pool => do
      let (p,pool') ← lowerGuard? a pool
      pure (.not p,pool')

private inductive ScoreProgram where
  | affine (form : NativeForm)
  | residue (intercept slope multiplier : NativeCoeff) (field : ℕ)
  | add (a b : ScoreProgram)
  | extremum (isMin : Bool) (a b : ScoreProgram)
  | choose (g : GuardProgram) (a b : ScoreProgram)
  | bind (index : IProgram) (body : ScoreProgram)

private def readScaledForm? (scale : ℚ) (a b : Coeff) : Option NativeForm := do
  let c ← readIndex? a.index
  let d ← readIndex? b.index
  pure ⟨NativeCoeff.make (scale*a.factor) c,NativeCoeff.make (scale*b.factor) d⟩

private def lowerScore? (scale : ℚ) (E : GExpr) (pool : FloorPool) :
    Option (ScoreProgram × FloorPool) :=
  match E with
  | .affine a b _ => do
      let f ← readScaledForm? scale a b
      pure (.affine f,pool.includeForm f)
  | .add a b => do
      let (p,pool') ← lowerScore? scale a pool
      let (q,pool'') ← lowerScore? scale b pool'
      pure (.add p q,pool'')
  | .scale c a => lowerScore? (scale*c) a pool
  | .choose g a b => do
      let (gp,pool') ← lowerGuard? g pool
      let (p,pool'') ← lowerScore? scale a pool'
      let (q,pool''') ← lowerScore? scale b pool''
      pure (.choose gp p q,pool''')
  | .min a b => do
      let (p,pool') ← lowerScore? scale a pool
      let (q,pool'') ← lowerScore? scale b pool'
      pure (.extremum (decide (0≤scale)) p q,pool'')
  | .max a b => do
      let (p,pool') ← lowerScore? scale a pool
      let (q,pool'') ← lowerScore? scale b pool'
      pure (.extremum (decide (scale<0)) p q,pool'')
  | .sum l h body => do
      let (lp,pool') ← lowerInteger? l pool
      let (hp,pool'') ← lowerInteger? h pool'
      if lp==hp then
        let (p,pool''') ← lowerScore? scale body pool''
        pure (.bind lp p,pool''')
      else none
  | .residue a => do
      let f ← readAffine? a.toAffine
      let (i,pool') := internFloor f pool
      let one : IndexForm := ⟨1,0,0,0⟩
      let c := NativeCoeff.make (scale*f.slope) one
      let a := NativeCoeff.make (scale*f.intercept) one
      let m := NativeCoeff.make scale one
      pure (.residue c a m i,((pool'.includeCoeff c).includeCoeff a).includeCoeff m)
  | .integer _ | .indexScale _ _ | .labels _ _ => none
termination_by structural E -- kernel-ok: structural recursion (termination_by structural)

private def FrozenForm.emitPair (D : ℕ) (r : NativeRun (FrozenForm × FrozenForm)) :
    HeadCompile.Run (Form × Form) :=
  ⟨r.lower.value,r.upper.value,(r.value.1.payload D,r.value.2.payload D)⟩

private theorem FrozenForm.single_emit (D : ℕ) (lo hi : NativePoint) (f : FrozenForm) :
    (NativeRun.single lo hi f).map (FrozenForm.emit D)=
      HeadCompile.single lo.value hi.value (f.payload D) := by
  simp only [NativeRun.single,HeadCompile.single,NativePoint.lt_iff]
  split <;> rfl

private theorem FrozenForm.extremumRun_emit (D : ℕ) (hD : 0<D)
    (isMin : Bool) (p : NativeRun (FrozenForm × FrozenForm)) :
    (FrozenForm.extremumRun isMin p).map (FrozenForm.emit D)=
      HeadCompile.extremumRun isMin (FrozenForm.emitPair D p) := by
  have hcross := FrozenForm.crossing_payload D hD p.value.1 p.value.2
  cases hc : FrozenForm.crossing p.value.1 p.value.2 with
  | none =>
      have hq : HeadCompile.crossing (p.value.1.payload D) (p.value.2.payload D)=none := by
        simpa only [hc,Option.map_none] using hcross.symm
      simp only [FrozenForm.extremumRun,hc,HeadCompile.extremumRun,FrozenForm.emitPair,hq,
        FrozenForm.single_emit,FrozenForm.pick_payload D hD,NativePoint.midpoint_value]
  | some c =>
      have hq : HeadCompile.crossing (p.value.1.payload D) (p.value.2.payload D)=some c.value := by
        simpa only [hc,Option.map_some] using hcross.symm
      by_cases hl : p.lower.value<c.value ∧ c.value<p.upper.value
      · simp only [FrozenForm.extremumRun,hc,HeadCompile.extremumRun,FrozenForm.emitPair,hq,
          Bool.and_eq_true,NativePoint.lt_iff,hl,true_and,ite_true,List.map_cons,List.map_nil,
          FrozenForm.emit,NativeRun.emit,HeadCompile.Run.map,
          FrozenForm.pick_payload D hD,NativePoint.midpoint_value]
      · simp only [FrozenForm.extremumRun,hc,HeadCompile.extremumRun,FrozenForm.emitPair,hq,
          Bool.and_eq_true,NativePoint.lt_iff,hl,ite_false,FrozenForm.single_emit,
          FrozenForm.pick_payload D hD,NativePoint.midpoint_value]

private theorem chartOverlap_map {α β γ α' β' γ' : Type}
    (fa : α → α') (fb : β → β') (fc : γ → γ')
    (f : α → β → γ) (f' : α' → β' → γ')
    (hf : ∀ a b, fc (f a b)=f' (fa a) (fb b))
    (a : HeadCompile.Run α) (b : HeadCompile.Run β) :
    (HeadCompile.Run.overlap f a b).map (HeadCompile.Run.map fc)=
      HeadCompile.Run.overlap f' (HeadCompile.Run.map fa a) (HeadCompile.Run.map fb b) := by
  simp only [HeadCompile.Run.overlap,HeadCompile.Run.map]
  split <;> simp_all only [List.map_cons,List.map_nil,HeadCompile.Run.map,ite_true,ite_false]

private theorem chartSweep_map {α β γ α' β' γ' : Type}
    (fa : α → α') (fb : β → β') (fc : γ → γ')
    (f : α → β → γ) (f' : α' → β' → γ')
    (hf : ∀ a b, fc (f a b)=f' (fa a) (fb b))
    (a : HeadCompile.Run α) (bs : List (HeadCompile.Run β)) :
    (((HeadCompile.Run.sweepOne f a bs).1.map (HeadCompile.Run.map fc)),
      ((HeadCompile.Run.sweepOne f a bs).2.map (HeadCompile.Run.map fb)))=
      HeadCompile.Run.sweepOne f' (HeadCompile.Run.map fa a) (bs.map (HeadCompile.Run.map fb)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      have h1 := congrArg Prod.fst ih
      have h2 := congrArg Prod.snd ih
      dsimp only at h1 h2
      by_cases hab : a.upper<b.upper
      · simp only [HeadCompile.Run.sweepOne,List.map_cons,
          show (HeadCompile.Run.map fa a).upper=a.upper from rfl,
          show (HeadCompile.Run.map fb b).upper=b.upper from rfl,hab,ite_true,
          chartOverlap_map fa fb fc f f' hf]
      · by_cases he : a.upper=b.upper
        · simp only [HeadCompile.Run.sweepOne,List.map_cons,
            show (HeadCompile.Run.map fa a).upper=a.upper from rfl,
            show (HeadCompile.Run.map fb b).upper=b.upper from rfl,he,lt_self_iff_false,ite_false,ite_true,
            chartOverlap_map fa fb fc f f' hf]
        · simp only [HeadCompile.Run.sweepOne,List.map_cons,
            show (HeadCompile.Run.map fa a).upper=a.upper from rfl,
            show (HeadCompile.Run.map fb b).upper=b.upper from rfl,hab,ite_false,he,List.map_append,
            chartOverlap_map fa fb fc f f' hf]
          rw [h1,h2]

private theorem chartOverlay_map {α β γ α' β' γ' : Type}
    (fa : α → α') (fb : β → β') (fc : γ → γ')
    (f : α → β → γ) (f' : α' → β' → γ')
    (hf : ∀ a b, fc (f a b)=f' (fa a) (fb b))
    (as : List (HeadCompile.Run α)) (bs : List (HeadCompile.Run β)) :
    (HeadCompile.Run.overlay f as bs).map (HeadCompile.Run.map fc)=
      HeadCompile.Run.overlay f' (as.map (HeadCompile.Run.map fa)) (bs.map (HeadCompile.Run.map fb)) := by
  induction as generalizing bs with
  | nil => rfl
  | cons a as ih =>
      have hs := chartSweep_map fa fb fc f f' hf a bs
      have h1 := congrArg Prod.fst hs
      have h2 := congrArg Prod.snd hs
      dsimp only at h1 h2
      simp only [HeadCompile.Run.overlay,List.map_cons,List.map_append]
      rw [ih,h1,h2]

private theorem FrozenForm.overlayPair_emit (D : ℕ)
    (as bs : List (NativeRun FrozenForm)) :
    (NativeRun.overlay Prod.mk as bs).map (FrozenForm.emitPair D)=
      HeadCompile.Run.overlay Prod.mk (as.map (FrozenForm.emit D)) (bs.map (FrozenForm.emit D)) := by
  let pairMap : FrozenForm × FrozenForm → Form × Form := fun p => (p.1.payload D,p.2.payload D)
  calc
    _ = ((NativeRun.overlay Prod.mk as bs).map NativeRun.emit).map (HeadCompile.Run.map pairMap) := by
      rw [List.map_map]
      rfl
    _ = (HeadCompile.Run.overlay Prod.mk (as.map NativeRun.emit) (bs.map NativeRun.emit)).map
        (HeadCompile.Run.map pairMap) := by rw [NativeRun.overlay_emit]
    _ = _ := by
      have hc : ∀ a b : FrozenForm, pairMap (a,b)=(a.payload D,b.payload D) := fun _ _ => rfl
      rw [chartOverlay_map (FrozenForm.payload D) (FrozenForm.payload D) pairMap Prod.mk Prod.mk hc]
      simp only [List.map_map,Function.comp_def]
      rfl

private theorem FrozenForm.extrema_emit (D : ℕ) (hD : 0<D) (isMin : Bool)
    (as bs : List (NativeRun FrozenForm)) :
    (FrozenForm.extrema isMin as bs).map (FrozenForm.emit D)=
      HeadCompile.extrema isMin (as.map (FrozenForm.emit D)) (bs.map (FrozenForm.emit D)) := by
  simp only [FrozenForm.extrema,HeadCompile.extrema,List.map_flatMap,
    FrozenForm.extremumRun_emit D hD]
  rw [← List.flatMap_map,FrozenForm.overlayPair_emit]

private noncomputable def GuardProgram.cont (env : List ℤ) (values : ℕ → ℤ) (x : ℝ) :
    GuardProgram → Prop
  | .constant value => value=true
  | .affine f strict => if strict then 0<formValue (f.payload env) x else 0≤formValue (f.payload env) x
  | .integer a b strict => if strict then a.eval env values<b.eval env values else a.eval env values≤b.eval env values
  | .and a b => a.cont env values x ∧ b.cont env values x
  | .or a b => a.cont env values x ∨ b.cont env values x
  | .not a => ¬a.cont env values x

private theorem lowerGuard?_correct (g : Guard) (pool : FloorPool)
    (p : GuardProgram) (out : FloorPool) (h : lowerGuard? g pool=some (p,out))
    (hp : pool.Coherent) : out.Coherent ∧ pool.Extends out ∧
      ∀ (values : ℕ → ℤ) (env : List ℤ) (x : ℝ), out.Ready values env x →
        (g.cont env x ↔ p.cont env values x) := by
  induction g generalizing pool p out with
  | affine a strict =>
      cases ha : a.coord with
      | reciprocal => simp [lowerGuard?,ha] at h
      | physical =>
          cases hf : readForm? a.intercept a.slope with
          | none => simp [lowerGuard?,ha,hf] at h
          | some f =>
              have he : (GuardProgram.affine f strict,pool.includeForm f)=(p,out) := by
                simpa [lowerGuard?,ha,hf] using h
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
              refine ⟨hp,fun _ h => h,?_⟩
              intro values env x _
              simp only [Guard.cont,GuardProgram.cont,readForm?_sound _ _ f hf env,
                formValue,Affine.cont,ha]
  | integer a b strict =>
      cases hpa : lowerInteger? a pool with
      | none => simp [lowerGuard?,hpa] at h
      | some pa =>
          rcases pa with ⟨pa,mid⟩
          cases hpb : lowerInteger? b mid with
          | none => simp [lowerGuard?,hpa,hpb] at h
          | some pb =>
              rcases pb with ⟨pb,last⟩
              have he : (GuardProgram.integer pa pb strict,last)=(p,out) := by
                simpa [lowerGuard?,hpa,hpb] using h
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
              obtain ⟨hm,hea,hva⟩ := lowerInteger?_correct a pool pa mid hpa hp
              obtain ⟨hl,heb,hvb⟩ := lowerInteger?_correct b mid pb last hpb hm
              refine ⟨hl,fun f hf => heb f (hea f hf),?_⟩
              intro values env x hv
              simp only [Guard.cont,GuardProgram.cont,hva values env x
                (mid.ready_of_extends last heb values env x hv),hvb values env x hv]
  | and a b ha hb | or a b ha hb =>
      cases hpa : lowerGuard? a pool with
      | none => simp [lowerGuard?,hpa] at h
      | some pa =>
          rcases pa with ⟨pa,mid⟩
          cases hpb : lowerGuard? b mid with
          | none => simp [lowerGuard?,hpa,hpb] at h
          | some pb =>
              rcases pb with ⟨pb,last⟩
              all_goals
                simp [lowerGuard?,hpa,hpb] at h
                obtain ⟨rfl,rfl⟩ := h
                obtain ⟨hm,hea,hva⟩ := ha pool pa mid hpa hp
                obtain ⟨hl,heb,hvb⟩ := hb mid pb last hpb hm
                refine ⟨hl,fun f hf => heb f (hea f hf),?_⟩
                intro values env x hv
                simp only [Guard.cont,GuardProgram.cont,
                  hva values env x (mid.ready_of_extends last heb values env x hv),hvb values env x hv]
  | not a ha =>
      cases hpa : lowerGuard? a pool with
      | none => simp [lowerGuard?,hpa] at h
      | some pa =>
          rcases pa with ⟨pa,last⟩
          have he : (GuardProgram.not pa,last)=(p,out) := by simpa [lowerGuard?,hpa] using h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          obtain ⟨hl,he,hv⟩ := ha pool pa last hpa hp
          exact ⟨hl,he,fun values env x h => not_congr (hv values env x h)⟩

private noncomputable def ScoreProgram.cont (env : List ℤ) (values : ℕ → ℤ) (x : ℝ) :
    ScoreProgram → ℝ
  | .affine f => formValue (f.payload env) x
  | .residue c a m i =>
      (c.value env : ℝ)+((a.value env : ℝ)-(m.value env : ℝ)*(values i : ℝ))*x
  | .add a b => a.cont env values x+b.cont env values x
  | .extremum isMin a b => if isMin then Min.min (a.cont env values x) (b.cont env values x)
      else Max.max (a.cont env values x) (b.cont env values x)
  | .choose g a b => by classical exact if g.cont env values x then a.cont env values x else b.cont env values x
  | .bind i a => a.cont (i.eval env values::env) values x

private theorem readScaledForm?_sound (scale : ℚ) (a b : Coeff) (f : NativeForm)
    (h : readScaledForm? scale a b=some f) (env : List ℤ) :
    f.payload env=scaleForm scale ⟨a.eval env,b.eval env⟩ := by
  cases ha : readIndex? a.index with
  | none => simp [readScaledForm?,ha] at h
  | some pa =>
      cases hb : readIndex? b.index with
      | none => simp [readScaledForm?,ha,hb] at h
      | some pb =>
          have hf : (⟨NativeCoeff.make (scale*a.factor) pa,
              NativeCoeff.make (scale*b.factor) pb⟩ : NativeForm)=f := by
            simpa [readScaledForm?,ha,hb] using h
          subst f
          simp only [NativeForm.payload,NativeCoeff.make_value,Coeff.eval,
            readIndex?_sound a.index pa ha env,readIndex?_sound b.index pb hb env,
            scaleForm,mul_assoc]

private theorem readAffine?_coeffs (a : Affine) (p : AffineOperand)
    (h : readAffine? a=some p) (env : List ℤ) :
    a.intercept.eval env=p.intercept ∧ a.slope.eval env=p.slope := by
  cases hc : GExpr.SparseCompile.closedCoeff? a.intercept with
  | none => simp [readAffine?,hc] at h
  | some c =>
      cases hd : GExpr.SparseCompile.closedCoeff? a.slope with
      | none => simp [readAffine?,hc,hd] at h
      | some d =>
          have hp : AffineOperand.make (match a.coord with | .physical => false | .reciprocal => true) c d=p := by
            simpa [readAffine?,hc,hd] using h
          subst p
          exact ⟨GExpr.SparseCompile.closedCoeff_eq a.intercept env hc,
            GExpr.SparseCompile.closedCoeff_eq a.slope env hd⟩

private theorem scaled_min (c : ℚ) (a b : ℝ) :
    (if decide (0≤c) then Min.min ((c:ℝ)*a) ((c:ℝ)*b) else Max.max ((c:ℝ)*a) ((c:ℝ)*b))=
      (c:ℝ)*Min.min a b := by
  by_cases hc : 0≤c
  · simp only [hc,decide_true,ite_true]
    exact (mul_min_of_nonneg a b (show (0:ℝ)≤(c:ℝ) by exact_mod_cast hc)).symm
  · simp only [hc,decide_false,Bool.false_eq_true,ite_false]
    have hn : (c:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hc)
    by_cases hab : a≤b
    · rw [min_eq_left hab,max_eq_left (mul_le_mul_of_nonpos_left hab hn)]
    · have hba := le_of_not_ge hab
      rw [min_eq_right hba,max_eq_right (mul_le_mul_of_nonpos_left hba hn)]

private theorem scaled_max (c : ℚ) (a b : ℝ) :
    (if decide (c<0) then Min.min ((c:ℝ)*a) ((c:ℝ)*b) else Max.max ((c:ℝ)*a) ((c:ℝ)*b))=
      (c:ℝ)*Max.max a b := by
  by_cases hc : c<0
  · simp only [hc,decide_true,ite_true]
    have hn : (c:ℝ)≤0 := by exact_mod_cast hc.le
    by_cases hab : a≤b
    · rw [max_eq_right hab,min_eq_right (mul_le_mul_of_nonpos_left hab hn)]
    · have hba := le_of_not_ge hab
      rw [max_eq_left hba,min_eq_left (mul_le_mul_of_nonpos_left hba hn)]
  · simp only [hc,decide_false,Bool.false_eq_true,ite_false]
    exact (mul_max_of_nonneg a b (show (0:ℝ)≤(c:ℝ) by exact_mod_cast (le_of_not_gt hc))).symm

private theorem lowerScore?_correct (E : GExpr) (scale : ℚ) (pool : FloorPool)
    (p : ScoreProgram) (out : FloorPool) (h : lowerScore? scale E pool=some (p,out))
    (hp : pool.Coherent) : out.Coherent ∧ pool.Extends out ∧
      ∀ (values : ℕ → ℤ) (env : List ℤ) (x : ℝ), out.Ready values env x → x≠0 →
        p.cont env values x=(scale:ℝ)*E.contAt env x := by
  induction E generalizing scale pool p out with
  | affine a b off =>
      cases hf : readScaledForm? scale a b with
      | none => simp [lowerScore?,hf] at h
      | some f =>
          have he : (ScoreProgram.affine f,pool.includeForm f)=(p,out) := by
            simpa [lowerScore?,hf] using h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          refine ⟨hp,fun _ h => h,?_⟩
          intro values env x _ _
          simp only [ScoreProgram.cont]
          rw [readScaledForm?_sound scale a b f hf env,formValue_scale]
          rfl
  | integer a => simp [lowerScore?] at h
  | indexScale c a ha => simp [lowerScore?] at h
  | labels order body ha => simp [lowerScore?] at h
  | add a b ha hb =>
      cases hpa : lowerScore? scale a pool with
      | none => simp [lowerScore?,hpa] at h
      | some pa =>
          rcases pa with ⟨pa,mid⟩
          cases hpb : lowerScore? scale b mid with
          | none => simp [lowerScore?,hpa,hpb] at h
          | some pb =>
              rcases pb with ⟨pb,last⟩
              have he : (ScoreProgram.add pa pb,last)=(p,out) := by
                simpa [lowerScore?,hpa,hpb] using h
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
              obtain ⟨hm,hea,hva⟩ := ha scale pool pa mid hpa hp
              obtain ⟨hl,heb,hvb⟩ := hb scale mid pb last hpb hm
              refine ⟨hl,fun f hf => heb f (hea f hf),?_⟩
              intro values env x hv hx
              simp only [ScoreProgram.cont,GExpr.contAt,mul_add,
                hva values env x (mid.ready_of_extends last heb values env x hv) hx,
                hvb values env x hv hx]
  | scale c a ha =>
      change lowerScore? (scale*c) a pool=some (p,out) at h
      obtain ⟨hl,he,hv⟩ := ha (scale*c) pool p out h hp
      refine ⟨hl,he,?_⟩
      intro values env x hr hx
      simpa only [GExpr.contAt,Rat.cast_mul,mul_assoc] using hv values env x hr hx
  | min a b ha hb | max a b ha hb =>
      cases hpa : lowerScore? scale a pool with
      | none => simp [lowerScore?,hpa] at h
      | some pa =>
          rcases pa with ⟨pa,mid⟩
          cases hpb : lowerScore? scale b mid with
          | none => simp [lowerScore?,hpa,hpb] at h
          | some pb =>
              rcases pb with ⟨pb,last⟩
              all_goals
                simp [lowerScore?,hpa,hpb] at h
                obtain ⟨rfl,rfl⟩ := h
                obtain ⟨hm,hea,hva⟩ := ha scale pool pa mid hpa hp
                obtain ⟨hl,heb,hvb⟩ := hb scale mid pb last hpb hm
                refine ⟨hl,fun f hf => heb f (hea f hf),?_⟩
                intro values env x hv hx
                simp only [ScoreProgram.cont,GExpr.contAt,
                  hva values env x (mid.ready_of_extends last heb values env x hv) hx,
                  hvb values env x hv hx]
                first | exact scaled_min scale _ _ | exact scaled_max scale _ _
  | choose g a b ha hb =>
      cases hg : lowerGuard? g pool with
      | none => simp [lowerScore?,hg] at h
      | some gp =>
          rcases gp with ⟨gp,mid⟩
          cases hpa : lowerScore? scale a mid with
          | none => simp [lowerScore?,hg,hpa] at h
          | some pa =>
              rcases pa with ⟨pa,mid'⟩
              cases hpb : lowerScore? scale b mid' with
              | none => simp [lowerScore?,hg,hpa,hpb] at h
              | some pb =>
                  rcases pb with ⟨pb,last⟩
                  have he : (ScoreProgram.choose gp pa pb,last)=(p,out) := by
                    simpa [lowerScore?,hg,hpa,hpb] using h
                  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
                  obtain ⟨hm,heg,hvg⟩ := lowerGuard?_correct g pool gp mid hg hp
                  obtain ⟨hm',hea,hva⟩ := ha scale mid pa mid' hpa hm
                  obtain ⟨hl,heb,hvb⟩ := hb scale mid' pb last hpb hm'
                  refine ⟨hl,fun f hf => heb f (hea f (heg f hf)),?_⟩
                  intro values env x hv hx
                  have hra := mid'.ready_of_extends last heb values env x hv
                  have hrg := mid.ready_of_extends mid' hea values env x hra
                  have hguard := hvg values env x hrg
                  classical
                  simp only [ScoreProgram.cont,GExpr.contAt,← hguard]
                  by_cases hgg : g.cont env x
                  · simp only [ite_eq_left hgg]
                    exact hva values env x hra hx
                  · simp only [ite_eq_right hgg]
                    exact hvb values env x hv hx
  | sum l u body ha =>
      cases hl : lowerInteger? l pool with
      | none => simp [lowerScore?,hl] at h
      | some lp =>
          rcases lp with ⟨lp,mid⟩
          cases hu : lowerInteger? u mid with
          | none => simp [lowerScore?,hl,hu] at h
          | some up =>
              rcases up with ⟨up,mid'⟩
              by_cases heq : lp=up
              · subst up
                cases hbody : lowerScore? scale body mid' with
                | none => simp [lowerScore?,hl,hu,hbody] at h
                | some bp =>
                    rcases bp with ⟨bp,last⟩
                    have he : (ScoreProgram.bind lp bp,last)=(p,out) := by
                      simpa [lowerScore?,hl,hu,hbody] using h
                    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
                    obtain ⟨hm,hel,hvl⟩ := lowerInteger?_correct l pool lp mid hl hp
                    obtain ⟨hm',heu,hvu⟩ := lowerInteger?_correct u mid lp mid' hu hm
                    obtain ⟨hb,heb,hvb⟩ := ha scale mid' bp last hbody hm'
                    refine ⟨hb,fun f hf => heb f (heu f (hel f hf)),?_⟩
                    intro values env x hv hx
                    have hru := mid'.ready_of_extends last heb values env x hv
                    have hrl := mid.ready_of_extends mid' heu values env x hru
                    have hidx (k : ℤ) : GExpr.indices k k=[k] := by
                      simp [GExpr.indices,show k+1-k=1 by omega]
                    simp only [GExpr.contAt,hvl values env x hrl,hvu values env x hru,
                      hidx,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
                      ScoreProgram.cont]
                    exact hvb values _ x (last.ready_env values env _ x hv) hx
              · simp [lowerScore?,hl,hu,heq] at h
  | residue a =>
      cases hf : readAffine? a.toAffine with
      | none => simp [lowerScore?,hf] at h
      | some f =>
          let one : IndexForm := ⟨1,0,0,0⟩
          let c := NativeCoeff.make (scale*f.slope) one
          let b := NativeCoeff.make (scale*f.intercept) one
          let m := NativeCoeff.make scale one
          let last := (((internFloor f pool).2.includeCoeff c).includeCoeff b).includeCoeff m
          have he : (ScoreProgram.residue c b m (internFloor f pool).1,last)=(p,out) := by
            simpa [lowerScore?,hf,c,b,m,last,one] using h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          have hfc := readAffine?_coherent a.toAffine f hf
          refine ⟨internFloor_coherent f hfc pool hp,internFloor_preserves f pool,?_⟩
          intro values env x hv hx
          have hcoeff := readAffine?_coeffs a.toAffine f hf env
          change a.intercept.eval env=f.intercept ∧ a.slope.eval env=f.slope at hcoeff
          have hfloor : values (internFloor f pool).1=⌊a.cont env x⌋ := by
            rw [internFloor_value f hfc pool hp values env x hv,
              ← readAffine?_sound a.toAffine f hf env x]
            rfl
          simp only [ScoreProgram.cont,c,b,m,NativeCoeff.make_value,one,IndexForm.eval,
            zero_mul,add_zero,mul_one,Int.cast_one,hfloor,GExpr.contAt]
          simp only [ReciprocalAffine.cont,ReciprocalAffine.toAffine,Affine.cont,
            hcoeff.1,hcoeff.2]
          push_cast
          field_simp [hx]
          <;> ring

private def NativeRun.read {α : Type} (r : HeadCompile.Run α) : NativeRun α :=
  ⟨NativePoint.ofRat r.lower,NativePoint.ofRat r.upper,r.value⟩

private theorem NativeRun.emit_read {α : Type} (r : HeadCompile.Run α) :
    (NativeRun.read r).emit=r := by
  cases r
  simp only [NativeRun.read,NativeRun.emit,NativePoint.ofRat_value]

/- One field stream per mathematical operand. The actual field List fixes the
   vector order; the pool's index certificate makes subsequent indexed reads
   exact. A completed band vector is frozen once, after this structural fold. -/
private def floorVector (env : List ℤ) (lo hi : ℚ) :
    List FloorField → List (NativeRun (List ℤ))
  | [] => NativeRun.single (NativePoint.ofRat lo) (NativePoint.ofRat hi) []
  | f::fs => NativeRun.overlay List.cons
      ((HeadCompile.Kernel.floorRuns env lo hi f.operand.affine).map NativeRun.read)
      (floorVector env lo hi fs)

private def freezeFloorVector (r : NativeRun (List ℤ)) : NativeRun (Array ℤ) :=
  r.map List.toArray

private def readFloor (values : Array ℤ) (i : ℕ) : ℤ := values[i]?.getD 0

private theorem readFloorStream_emit (env : List ℤ) (lo hi : ℚ) (a : Affine) :
    ((HeadCompile.Kernel.floorRuns env lo hi a).map NativeRun.read).map NativeRun.emit=
      HeadCompile.floorRuns env lo hi a := by
  simp only [List.map_map,Function.comp_def,NativeRun.emit_read,List.map_id',HeadCompile.Kernel.floorRuns_eq]

private theorem floorVector_partition (env : List ℤ) (lo hi : ℚ) (hlo : 0<lo)
    (fs : List FloorField) :
    HeadCompile.Run.Partition lo hi ((floorVector env lo hi fs).map NativeRun.emit) := by
  induction fs with
  | nil =>
      simpa only [floorVector,NativeRun.single_emit,NativePoint.ofRat_value] using
        HeadCompile.single_partition lo hi ([] : List ℤ)
  | cons f fs ih =>
      simp only [floorVector,NativeRun.overlay_emit,readFloorStream_emit]
      exact HeadCompile.Run.partition_overlay List.cons lo hi _ _
        (HeadCompile.floorRuns_partition env lo hi f.operand.affine hlo) ih

private theorem floorVector_sound (env : List ℤ) (lo hi : ℚ) (fs : List FloorField)
    (r : NativeRun (List ℤ)) (hr : r∈floorVector env lo hi fs) (x : ℝ)
    (hx : r.emit.Active x) (hx0 : 0<x) :
    r.value=fs.map (fun f => ⌊f.operand.affine.cont env x⌋) := by
  induction fs generalizing r with
  | nil =>
      simp only [floorVector,NativeRun.single] at hr
      split at hr
      · simp only [List.mem_singleton] at hr
        subst r
        rfl
      · simp at hr
  | cons f fs ih =>
      have hr' : r.emit∈HeadCompile.Run.overlay List.cons
          (HeadCompile.floorRuns env lo hi f.operand.affine)
          ((floorVector env lo hi fs).map NativeRun.emit) := by
        rw [← readFloorStream_emit env lo hi f.operand.affine,← NativeRun.overlay_emit]
        exact List.mem_map.mpr ⟨r,hr,rfl⟩
      obtain ⟨a,ha,b,hb,hov⟩ := HeadCompile.Run.overlay_sound List.cons _ _ r.emit hr'
      have hv := HeadCompile.Run.overlap_active List.cons a b r.emit hov x hx
      obtain ⟨b',hb',hbeq⟩ := List.mem_map.mp hb
      subst b
      have hfa := HeadCompile.floorRuns_sound env lo hi f.operand.affine a ha x hv.1 hx0
      have hfb := ih b' hb' hv.2.1
      change r.emit.value=_
      rw [hv.2.2,hfa]
      change ⌊f.operand.affine.cont env x⌋::b'.value=_
      rw [hfb]
      rfl

private theorem floorVector_ready (env : List ℤ) (lo hi : ℚ) (pool : FloorPool)
    (r : NativeRun (List ℤ)) (hr : r∈floorVector env lo hi pool.fields) (x : ℝ)
    (hx : r.emit.Active x) (hx0 : 0<x) :
    pool.Ready (readFloor r.value.toArray) env x := by
  have hv := floorVector_sound env lo hi pool.fields r hr x hx hx0
  have hlen : pool.fields.length=pool.next := by
    have h := congrArg List.length pool.indexed
    simpa only [List.length_map,List.length_range] using h
  intro f hf
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hf
  have hil : i<pool.next := by
    obtain ⟨hil,_⟩ := List.getElem?_eq_some_iff.mp hi
    omega
  have hindex := congrArg (fun fs : List ℕ => fs[i]?) pool.indexed
  simp only [List.getElem?_map,hi,Option.map_some,List.getElem?_range hil] at hindex
  have heq : f.index=i := Option.some.inj hindex
  simp only [readFloor,List.getElem?_toArray,hv,List.getElem?_map,heq,hi,
    Option.map_some,Option.getD_some]

private def finalizeCoeff? (D : ℕ) (c : NativeCoeff) : Option IndexForm :=
  if c.denominator ∣ D then some (c.scaled D) else none

private theorem finalizeCoeff?_sound (D : ℕ) (hD : 0<D) (c : NativeCoeff) (p : IndexForm)
    (h : finalizeCoeff? D c=some p) (env : List ℤ) :
    (p.eval env : ℚ)/(D:ℚ)=c.value env := by
  unfold finalizeCoeff? at h
  split at h
  · rename_i hc
    have he := Option.some.inj h
    subst p
    exact NativeCoeff.scaled_value D hD c c.positive hc env
  · contradiction

private def finalizeForm? (D : ℕ) (f : NativeForm) : Option IntegerForm := do
  let c ← finalizeCoeff? D f.intercept
  let d ← finalizeCoeff? D f.slope
  pure ⟨c,d⟩

private inductive BandGuard where
  | constant (value : Bool)
  | integer (a b : IProgram) (strict : Bool)
  | and (a b : BandGuard)
  | or (a b : BandGuard)
  | not (a : BandGuard)

private def BandGuard.eval (env : List ℤ) (values : ℕ → ℤ) : BandGuard → Bool
  | .constant value => value
  | .integer a b strict => if strict then decide (a.eval env values<b.eval env values)
      else decide (a.eval env values≤b.eval env values)
  | .and a b => a.eval env values && b.eval env values
  | .or a b => a.eval env values || b.eval env values
  | .not a => !(a.eval env values)

private def finalizeGuard? : GuardProgram → Option BandGuard
  | .constant value => some (.constant value)
  | .affine _ _ => none
  | .integer a b strict => some (.integer a b strict)
  | .and a b => do
      let a' ← finalizeGuard? a
      let b' ← finalizeGuard? b
      pure (.and a' b')
  | .or a b => do
      let a' ← finalizeGuard? a
      let b' ← finalizeGuard? b
      pure (.or a' b')
  | .not a => do
      let a' ← finalizeGuard? a
      pure (.not a')

private inductive BandScore where
  | affine (form : IntegerForm)
  | residue (intercept slope multiplier : IndexForm) (field : ℕ)
  | add (a b : BandScore)
  | extremum (isMin : Bool) (a b : BandScore)
  | choose (g : BandGuard) (a b : BandScore)
  | bind (index : IProgram) (body : BandScore)

private def finalizeScore? (D : ℕ) : ScoreProgram → Option BandScore
  | .affine f => do
      let f' ← finalizeForm? D f
      pure (.affine f')
  | .residue c a m i => do
      let c' ← finalizeCoeff? D c
      let a' ← finalizeCoeff? D a
      let m' ← finalizeCoeff? D m
      pure (.residue c' a' m' i)
  | .add a b => do
      let a' ← finalizeScore? D a
      let b' ← finalizeScore? D b
      pure (.add a' b')
  | .extremum isMin a b => do
      let a' ← finalizeScore? D a
      let b' ← finalizeScore? D b
      pure (.extremum isMin a' b')
  | .choose g a b => do
      let g' ← finalizeGuard? g
      let a' ← finalizeScore? D a
      let b' ← finalizeScore? D b
      pure (.choose g' a' b')
  | .bind i a => do
      let a' ← finalizeScore? D a
      pure (.bind i a')

/- All fields are finalized before this band recursion. This evaluator contains
   only native integer arithmetic, indexed field reads and native endpoint keys. -/
private def BandScore.run (env : List ℤ) (values : ℕ → ℤ) (lo hi : NativePoint) :
    BandScore → List (NativeRun FrozenForm)
  | .affine f => NativeRun.single lo hi (f.freeze env)
  | .residue c a m i => NativeRun.single lo hi
      ⟨c.eval env,a.eval env-m.eval env*values i⟩
  | .add a b => NativeRun.overlay FrozenForm.add (a.run env values lo hi) (b.run env values lo hi)
  | .extremum isMin a b => FrozenForm.extrema isMin (a.run env values lo hi) (b.run env values lo hi)
  | .choose g a b => if g.eval env values then a.run env values lo hi else b.run env values lo hi
  | .bind i a => a.run (i.eval env values::env) values lo hi

private theorem finalizeForm?_sound (D : ℕ) (hD : 0<D) (f : NativeForm) (p : IntegerForm)
    (h : finalizeForm? D f=some p) (env : List ℤ) :
    p.payload D env=f.payload env := by
  cases hc : finalizeCoeff? D f.intercept with
  | none => simp [finalizeForm?,hc] at h
  | some c =>
      cases hd : finalizeCoeff? D f.slope with
      | none => simp [finalizeForm?,hc,hd] at h
      | some d =>
          have he : (⟨c,d⟩ : IntegerForm)=p := by simpa [finalizeForm?,hc,hd] using h
          subst p
          simp only [IntegerForm.payload,NativeForm.payload,
            finalizeCoeff?_sound D hD f.intercept c hc env,
            finalizeCoeff?_sound D hD f.slope d hd env]

private theorem finalizeGuard?_sound (g : GuardProgram) (p : BandGuard)
    (h : finalizeGuard? g=some p) (env : List ℤ) (values : ℕ → ℤ) (x : ℝ) :
    (p.eval env values=true ↔ g.cont env values x) := by
  induction g generalizing p with
  | constant value =>
      have he : BandGuard.constant value=p := by simpa [finalizeGuard?] using h
      subst p
      rfl
  | affine f strict => simp [finalizeGuard?] at h
  | integer a b strict =>
      have he : BandGuard.integer a b strict=p := by simpa [finalizeGuard?] using h
      subst p
      cases strict <;> simp [BandGuard.eval,GuardProgram.cont]
  | and a b ha hb | or a b ha hb =>
      cases hpa : finalizeGuard? a with
      | none => simp [finalizeGuard?,hpa] at h
      | some pa =>
          cases hpb : finalizeGuard? b with
          | none => simp [finalizeGuard?,hpa,hpb] at h
          | some pb =>
              all_goals
                simp [finalizeGuard?,hpa,hpb] at h
                subst p
                simp only [BandGuard.eval,GuardProgram.cont,Bool.and_eq_true,Bool.or_eq_true,
                  ha pa hpa,hb pb hpb]
  | not a ha =>
      cases hpa : finalizeGuard? a with
      | none => simp [finalizeGuard?,hpa] at h
      | some pa =>
          have he : BandGuard.not pa=p := by simpa [finalizeGuard?,hpa] using h
          subst p
          simp only [BandGuard.eval,GuardProgram.cont,Bool.not_eq_true']
          rw [← ha pa hpa]
          cases pa.eval env values <;> decide

private noncomputable def BandScore.cont (D : ℕ) (env : List ℤ) (values : ℕ → ℤ) (x : ℝ) :
    BandScore → ℝ
  | .affine f => formValue (f.payload D env) x
  | .residue c a m i => (((c.eval env:ℚ)/(D:ℚ):ℚ):ℝ)+
      ((((a.eval env:ℚ)/(D:ℚ):ℚ):ℝ)-(((m.eval env:ℚ)/(D:ℚ):ℚ):ℝ)*(values i:ℝ))*x
  | .add a b => a.cont D env values x+b.cont D env values x
  | .extremum isMin a b => if isMin then Min.min (a.cont D env values x) (b.cont D env values x)
      else Max.max (a.cont D env values x) (b.cont D env values x)
  | .choose g a b => if g.eval env values then a.cont D env values x else b.cont D env values x
  | .bind i a => a.cont D (i.eval env values::env) values x

private theorem finalizeScore?_sound (D : ℕ) (hD : 0<D) (E : ScoreProgram) (p : BandScore)
    (h : finalizeScore? D E=some p) : ∀ (env : List ℤ) (values : ℕ → ℤ) (x : ℝ),
      p.cont D env values x=E.cont env values x := by
  induction E generalizing p with
  | affine f =>
      cases hf : finalizeForm? D f with
      | none => simp [finalizeScore?,hf] at h
      | some f' =>
          have he : BandScore.affine f'=p := by simpa [finalizeScore?,hf] using h
          subst p
          intro env values x
          simp only [BandScore.cont,ScoreProgram.cont,finalizeForm?_sound D hD f f' hf env]
  | residue c a m i =>
      cases hc : finalizeCoeff? D c with
      | none => simp [finalizeScore?,hc] at h
      | some c' =>
          cases ha : finalizeCoeff? D a with
          | none => simp [finalizeScore?,hc,ha] at h
          | some a' =>
              cases hm : finalizeCoeff? D m with
              | none => simp [finalizeScore?,hc,ha,hm] at h
              | some m' =>
                  have he : BandScore.residue c' a' m' i=p := by simpa [finalizeScore?,hc,ha,hm] using h
                  subst p
                  intro env values x
                  simp only [BandScore.cont,ScoreProgram.cont,
                    finalizeCoeff?_sound D hD c c' hc env,
                    finalizeCoeff?_sound D hD a a' ha env,
                    finalizeCoeff?_sound D hD m m' hm env]
  | add a b ha hb | extremum isMin a b ha hb =>
      cases hpa : finalizeScore? D a with
      | none => simp [finalizeScore?,hpa] at h
      | some pa =>
          cases hpb : finalizeScore? D b with
          | none => simp [finalizeScore?,hpa,hpb] at h
          | some pb =>
              all_goals
                simp [finalizeScore?,hpa,hpb] at h
                subst p
                intro env values x
                simp only [BandScore.cont,ScoreProgram.cont,ha pa hpa env values x,hb pb hpb env values x]
  | choose g a b ha hb =>
      cases hg : finalizeGuard? g with
      | none => simp [finalizeScore?,hg] at h
      | some gp =>
          cases hpa : finalizeScore? D a with
          | none => simp [finalizeScore?,hg,hpa] at h
          | some pa =>
              cases hpb : finalizeScore? D b with
              | none => simp [finalizeScore?,hg,hpa,hpb] at h
              | some pb =>
                  have he : BandScore.choose gp pa pb=p := by simpa [finalizeScore?,hg,hpa,hpb] using h
                  subst p
                  intro env values x
                  have hguard := finalizeGuard?_sound g gp hg env values x
                  classical
                  simp only [BandScore.cont,ScoreProgram.cont,ha pa hpa env values x,hb pb hpb env values x,
                    hguard]
  | bind i a ha =>
      cases hpa : finalizeScore? D a with
      | none => simp [finalizeScore?,hpa] at h
      | some pa =>
          have he : BandScore.bind i pa=p := by simpa [finalizeScore?,hpa] using h
          subst p
          intro env values x
          exact ha pa hpa _ _ _

private theorem FrozenForm.overlayAdd_emit (D : ℕ)
    (as bs : List (NativeRun FrozenForm)) :
    (NativeRun.overlay FrozenForm.add as bs).map (FrozenForm.emit D)=
      HeadCompile.Run.overlay addForms (as.map (FrozenForm.emit D)) (bs.map (FrozenForm.emit D)) := by
  calc
    _ = ((NativeRun.overlay FrozenForm.add as bs).map NativeRun.emit).map
        (HeadCompile.Run.map (FrozenForm.payload D)) := by
      rw [List.map_map]
      rfl
    _ = (HeadCompile.Run.overlay FrozenForm.add (as.map NativeRun.emit) (bs.map NativeRun.emit)).map
        (HeadCompile.Run.map (FrozenForm.payload D)) := by rw [NativeRun.overlay_emit]
    _ = _ := by
      rw [chartOverlay_map (FrozenForm.payload D) (FrozenForm.payload D) (FrozenForm.payload D)
        FrozenForm.add addForms (FrozenForm.add_payload D)]
      simp only [List.map_map,Function.comp_def]
      rfl

private theorem BandScore.run_partition (D : ℕ) (hD : 0<D) (E : BandScore)
    (env : List ℤ) (values : ℕ → ℤ) (lo hi : NativePoint) :
    HeadCompile.Run.Partition lo.value hi.value
      ((E.run env values lo hi).map (FrozenForm.emit D)) := by
  induction E generalizing env with
  | affine f =>
      simpa only [BandScore.run,FrozenForm.single_emit] using
        HeadCompile.single_partition lo.value hi.value ((f.freeze env).payload D)
  | residue c a m i =>
      simpa only [BandScore.run,FrozenForm.single_emit] using
        HeadCompile.single_partition lo.value hi.value
          ((⟨c.eval env,a.eval env-m.eval env*values i⟩ : FrozenForm).payload D)
  | add a b ha hb =>
      simp only [BandScore.run,FrozenForm.overlayAdd_emit]
      exact HeadCompile.Run.partition_overlay addForms lo.value hi.value _ _ (ha env) (hb env)
  | extremum isMin a b ha hb =>
      simp only [BandScore.run,FrozenForm.extrema_emit D hD]
      exact HeadCompile.extrema_partition isMin lo.value hi.value _ _ (ha env) (hb env)
  | choose g a b ha hb =>
      simp only [BandScore.run]
      split
      · exact ha env
      · exact hb env
  | bind i a ha => exact ha _

private theorem NativeRun.single_value {α : Type} (lo hi : NativePoint) (value : α)
    (r : NativeRun α) (hr : r∈NativeRun.single lo hi value) : r.value=value := by
  unfold NativeRun.single at hr
  split at hr
  · simp only [List.mem_singleton] at hr
    subst r
    rfl
  · simp at hr

private theorem BandScore.run_sound (D : ℕ) (hD : 0<D) (E : BandScore)
    (env : List ℤ) (values : ℕ → ℤ) (lo hi : NativePoint)
    (r : NativeRun FrozenForm) (hr : r∈E.run env values lo hi) (x : ℝ) (hx : r.emit.Active x) :
    formValue (r.value.payload D) x=E.cont D env values x := by
  induction E generalizing env r with
  | affine f =>
      have hv := NativeRun.single_value lo hi (f.freeze env) r hr
      rw [hv]
      rfl
  | residue c a m i =>
      have hv := NativeRun.single_value lo hi
        (⟨c.eval env,a.eval env-m.eval env*values i⟩ : FrozenForm) r hr
      rw [hv]
      simp only [FrozenForm.payload,BandScore.cont,formValue,Rat.cast_div,Rat.cast_intCast,
        Int.cast_sub,Int.cast_mul,Rat.cast_sub,Rat.cast_mul]
      ring
  | add a b ha hb =>
      have hr' : FrozenForm.emit D r∈HeadCompile.Run.overlay addForms
          ((a.run env values lo hi).map (FrozenForm.emit D))
          ((b.run env values lo hi).map (FrozenForm.emit D)) := by
        rw [← FrozenForm.overlayAdd_emit]
        exact List.mem_map.mpr ⟨r,hr,rfl⟩
      obtain ⟨ra,hra,rb,hrb,hov⟩ := HeadCompile.Run.overlay_sound addForms _ _ (FrozenForm.emit D r) hr'
      have hv := HeadCompile.Run.overlap_active addForms ra rb (FrozenForm.emit D r) hov x hx
      obtain ⟨ra',hra',haeq⟩ := List.mem_map.mp hra
      obtain ⟨rb',hrb',hbeq⟩ := List.mem_map.mp hrb
      subst ra
      subst rb
      change formValue (FrozenForm.emit D r).value x=_
      rw [hv.2.2,formValue_add]
      change formValue (ra'.value.payload D) x+formValue (rb'.value.payload D) x=_
      rw [ha env ra' hra' hv.1,hb env rb' hrb' hv.2.1]
      rfl
  | extremum isMin a b ha hb =>
      have hr' : FrozenForm.emit D r∈HeadCompile.extrema isMin
          ((a.run env values lo hi).map (FrozenForm.emit D))
          ((b.run env values lo hi).map (FrozenForm.emit D)) := by
        rw [← FrozenForm.extrema_emit D hD]
        exact List.mem_map.mpr ⟨r,hr,rfl⟩
      have hleft : ∀ q∈(a.run env values lo hi).map (FrozenForm.emit D), q.Active x →
          formValue q.value x=a.cont D env values x := by
        intro q hq hqx
        obtain ⟨q',hq',rfl⟩ := List.mem_map.mp hq
        exact ha env q' hq' hqx
      have hright : ∀ q∈(b.run env values lo hi).map (FrozenForm.emit D), q.Active x →
          formValue q.value x=b.cont D env values x := by
        intro q hq hqx
        obtain ⟨q',hq',rfl⟩ := List.mem_map.mp hq
        exact hb env q' hq' hqx
      exact HeadCompile.extrema_sound isMin _ _ _ _ x hleft hright (FrozenForm.emit D r) hr' hx
  | choose g a b ha hb =>
      cases hg : g.eval env values <;> simp only [BandScore.run,BandScore.cont,hg] at hr ⊢
      · exact hb env r hr hx
      · exact ha env r hr hx
  | bind i a ha => exact ha _ r hr hx

private theorem runCompiled_correct (D : ℕ) (hD : 0<D) (E : GExpr)
    (pool out : FloorPool) (p : ScoreProgram) (code : BandScore)
    (hp : pool.Coherent) (hlower : lowerScore? 1 E pool=some (p,out))
    (hfinal : finalizeScore? D p=some code) (env : List ℤ) (values : ℕ → ℤ)
    (lo hi : NativePoint) (hlo : 0<lo.value)
    (hready : ∀ x : ℝ, (lo.value:ℝ)<x ∧ x<(hi.value:ℝ) → out.Ready values env x) :
    GExpr.ChartCompile.Correct E env lo.value hi.value
      ((code.run env values lo hi).map (FrozenForm.emit D)) := by
  have hpart := BandScore.run_partition D hD code env values lo hi
  obtain ⟨_,_,hsyntax⟩ := lowerScore?_correct E 1 pool p out hlower hp
  refine ⟨hpart,Filter.Eventually.of_forall ?_⟩
  intro x r hr hx
  obtain ⟨r',hr',rfl⟩ := List.mem_map.mp hr
  have hb := hpart.bounds (FrozenForm.emit D r') (List.mem_map.mpr ⟨r',hr',rfl⟩)
  have hw : (lo.value:ℝ)<x ∧ x<(hi.value:ℝ) :=
    ⟨(Rat.cast_le.mpr hb.1).trans_lt hx.1,hx.2.trans_le (Rat.cast_le.mpr hb.2.2)⟩
  have hx0 : 0<x := (Rat.cast_pos.mpr hlo).trans hw.1
  calc
    _ = code.cont D env values x := BandScore.run_sound D hD code env values lo hi r' hr' x hx
    _ = p.cont env values x := finalizeScore?_sound D hD p code hfinal env values x
    _ = E.contAt env x := by
      simpa only [Rat.cast_one,one_mul] using hsyntax values env x (hready x hw) hx0.ne'

private def FrozenForm.scaleInt (z : ℤ) (f : FrozenForm) : FrozenForm :=
  ⟨z*f.intercept,z*f.slope⟩

private abbrev FieldChart := List (NativeRun FrozenForm)

private def fieldLine (lo hi : NativePoint) (u v : ℤ) : FieldChart :=
  NativeRun.single lo hi ⟨u,v⟩

private def fieldAdd (a b : FieldChart) : FieldChart := NativeRun.overlay FrozenForm.add a b
private def fieldNeg (a : FieldChart) : FieldChart := a.map (NativeRun.map FrozenForm.neg)
private def fieldSub (a b : FieldChart) : FieldChart := fieldAdd a (fieldNeg b)
private def fieldScale (z : ℤ) (a : FieldChart) : FieldChart := a.map (NativeRun.map (FrozenForm.scaleInt z))
private def fieldMax (a b : FieldChart) : FieldChart := FrozenForm.extrema false a b
private def fieldMin (a b : FieldChart) : FieldChart := FrozenForm.extrema true a b

private def fieldWidth (lo hi : NativePoint) (a b : FieldChart) : FieldChart :=
  fieldMax (fieldLine lo hi 0 0) (fieldSub b a)

private def fieldAbs (a : FieldChart) : FieldChart := fieldMax a (fieldNeg a)

/- These are pre-scaled literal fields, not rational operations in a band loop.
   Half coefficients are prepared with the common denominator in the header. -/
private structure PivotConstants where
  unit : ℤ
  halfUnit : ℤ
  move : ℤ
  principalHalf : ℤ
  foldHalf : ℤ
  suffix : ℤ
  halfGap : ℤ
  debit : ℤ

private structure PivotBand where
  principal : ℤ
  total : ℤ
  delta : ℤ
  sector : ℤ
  degreeOne : Bool
  hasHalf : Bool

private structure ShapeFields where
  mass : FieldChart
  delta : FieldChart
  exception : FieldChart
  exceptionPrime : FieldChart
  shared : FieldChart

private structure TagFields where
  period : ℤ
  lower : FieldChart
  upper : FieldChart
  width : FieldChart
  complement : FieldChart
  lowerHalf : FieldChart
  upperHalf : FieldChart

private def shapeFields (c : PivotConstants) (band : PivotBand) (lo hi : NativePoint) : ShapeFields :=
  let zero := fieldLine lo hi 0 0
  let x := fieldLine lo hi 0 c.unit
  let move := fieldLine lo hi c.move 0
  let principal := fieldLine lo hi (2*c.principalHalf) 0
  let finish := fieldLine lo hi (2*c.foldHalf) 0
  let halfLeft := fieldLine lo hi (-c.principalHalf)
    (if band.degreeOne then c.unit else band.principal*c.halfUnit)
  let halfRight := fieldLine lo hi c.foldHalf
    (if band.degreeOne then -c.unit else -band.total*c.halfUnit)
  let mass := fieldAdd move (fieldAdd
    (if band.degreeOne then fieldAbs halfLeft else halfLeft) (fieldAbs halfRight))
  let delta := fieldAbs (fieldLine lo hi c.suffix (-band.delta*c.unit))
  let exception := if band.degreeOne then
    fieldWidth lo hi (fieldMax zero (fieldLine lo hi (2*c.foldHalf) (-c.unit))) x else zero
  let exceptionPrime := if band.degreeOne then
    fieldWidth lo hi (fieldMax zero (fieldMax move (fieldLine lo hi (2*c.foldHalf) (-c.unit))))
      (fieldMin x finish) else zero
  let shared := if band.degreeOne then
    fieldWidth lo hi
      (fieldMax move (fieldMax zero (fieldMax
        (fieldLine lo hi (2*c.principalHalf) (-c.unit))
        (fieldLine lo hi (2*c.foldHalf) (-c.unit)))))
      (fieldMin x (fieldMin principal finish)) else zero
  ⟨mass,delta,exception,exceptionPrime,shared⟩

private def tagFields (c : PivotConstants) (band : PivotBand) (j : ℤ)
    (lo hi : NativePoint) : TagFields :=
  let zero := fieldLine lo hi 0 0
  let x := fieldLine lo hi 0 c.unit
  let move := fieldLine lo hi c.move 0
  let principal := 2*c.principalHalf
  let finish := 2*c.foldHalf
  let C := if band.degreeOne then j else if j<band.principal then band.principal-1 else band.principal
  let T := if band.degreeOne then j+1 else if j<band.principal then band.total
    else if j<band.total then band.total-1 else band.total+1
  let lower := fieldMax move (fieldMax zero (fieldMax
    (fieldLine lo hi principal (-C*c.unit)) (fieldLine lo hi finish (-T*c.unit))))
  let upper := fieldMin x (fieldMin
    (fieldLine lo hi principal ((1-C)*c.unit)) (fieldLine lo hi finish ((1-T)*c.unit)))
  let width := fieldWidth lo hi lower upper
  let presenceUpper := if j<band.principal then principal else finish
  let occupied := fieldWidth lo hi (fieldMax move (fieldLine lo hi 0 (j*c.unit)))
    (fieldMin (fieldLine lo hi presenceUpper 0) (fieldLine lo hi 0 ((j+1)*c.unit)))
  let presence := if j<band.principal then fieldSub x occupied
    else if j<band.total then fieldSub x occupied else occupied
  let complement := fieldSub presence width
  let seam := fieldLine lo hi c.halfGap (c.halfUnit-band.sector*c.unit)
  let lowerHalf := if band.hasHalf then fieldWidth lo hi lower (fieldMin upper seam) else width
  let upperHalf := if band.hasHalf then fieldWidth lo hi (fieldMax lower seam) upper else zero
  ⟨j,lower,upper,width,complement,lowerHalf,upperHalf⟩

/- A gain consumes the stored fields. It does not rebuild endpoints, widths,
   mass, residues or floor charts. -/
private def tagGainFields (band : PivotBand) (shape : ShapeFields) (tag : TagFields)
    (lo hi : NativePoint) : FieldChart :=
  let exceptional := band.degreeOne && tag.period==1
  let f := if exceptional then shape.exception else fieldLine lo hi 0 0
  let f' := if exceptional then shape.exceptionPrime else fieldLine lo hi 0 0
  let common := fieldAdd (fieldSub (fieldAdd (fieldScale 2 tag.width) tag.complement) shape.mass) f
  let solo := fieldAdd tag.width f'
  if band.hasHalf then fieldMax solo (fieldMax (fieldSub common tag.lowerHalf) (fieldSub common tag.upperHalf))
  else fieldMax solo common

private def periodKeys (band : PivotBand) : List ℤ :=
  if band.degreeOne then [1,2] else [band.principal-1,band.total-1,band.total]

private def uniquePeriodKeys (keys : List ℤ) : List ℤ :=
  keys.foldl (fun seen j => if seen.contains j then seen else seen++[j]) []

private def pivotFields (c : PivotConstants) (band : PivotBand) (lo hi : NativePoint) :
    ShapeFields × List TagFields :=
  let shape := shapeFields c band lo hi
  let tags := (uniquePeriodKeys (periodKeys band)).map (fun j => tagFields c band j lo hi)
  (shape,tags)

private def consumePivotFields (c : PivotConstants) (band : PivotBand) (lo hi : NativePoint)
    (fields : ShapeFields × List TagFields) : FieldChart :=
  let seed := fieldAdd fields.1.delta fields.1.shared
  let gain := fields.2.foldl (fun acc tag => fieldMax acc (tagGainFields band fields.1 tag lo hi)) seed
  fieldMin (fieldLine lo hi 0 0) (fieldAdd gain (fieldLine lo hi c.debit 0))

private def scaledConstant? (D : ℕ) (q : ℚ) : Option ℤ :=
  if q.den ∣ D then some (q.num*(D/q.den : ℕ)) else none

private theorem scaledConstant?_sound (D : ℕ) (hD : 0<D) (q : ℚ) (z : ℤ)
    (h : scaledConstant? D q=some z) : (z:ℚ)/(D:ℚ)=q := by
  unfold scaledConstant? at h
  split at h
  · rename_i hd
    have he := Option.some.inj h
    subst z
    exact GExpr.ChartEvents.scaled_coefficient q D hD hd
  · contradiction

private def pivotConstantArguments (s g gh debit : ℚ) : List ℚ :=
  [1,1/2,g,(1+g)/2,(1+g+2*s)/2,s,g-gh,debit]

private def includePivotConstants (pool : FloorPool) (s g gh debit : ℚ) : FloorPool :=
  (pivotConstantArguments s g gh debit).foldl
    (fun pool q => pool.includeCoeff (NativeCoeff.make q ⟨1,0,0,0⟩)) pool

private def preparePivotConstants? (D : ℕ) (s g gh debit : ℚ) : Option PivotConstants := do
  let unit ← scaledConstant? D 1
  let halfUnit ← scaledConstant? D (1/2)
  let move ← scaledConstant? D g
  let principalHalf ← scaledConstant? D ((1+g)/2)
  let foldHalf ← scaledConstant? D ((1+g+2*s)/2)
  let suffix ← scaledConstant? D s
  let halfGap ← scaledConstant? D (g-gh)
  let debit ← scaledConstant? D debit
  pure ⟨unit,halfUnit,move,principalHalf,foldHalf,suffix,halfGap,debit⟩

private def FieldCorrect (D : ℕ) (lo hi : NativePoint) (F : ℝ → ℝ) (chart : FieldChart) : Prop :=
  HeadCompile.Run.Partition lo.value hi.value (chart.map (FrozenForm.emit D)) ∧
    ∀ r∈chart, ∀ x : ℝ, r.emit.Active x → formValue (r.value.payload D) x=F x

private theorem fieldLine_correct (D : ℕ) (lo hi : NativePoint) (u v : ℤ) :
    FieldCorrect D lo hi (fun x => formValue ((⟨u,v⟩ : FrozenForm).payload D) x) (fieldLine lo hi u v) := by
  refine ⟨?_,?_⟩
  · simpa only [fieldLine,FrozenForm.single_emit] using
      HeadCompile.single_partition lo.value hi.value ((⟨u,v⟩ : FrozenForm).payload D)
  · intro r hr x _
    have hv := NativeRun.single_value lo hi (⟨u,v⟩ : FrozenForm) r hr
    rw [hv]

private theorem fieldAdd_correct (D : ℕ) (lo hi : NativePoint) (A B : ℝ → ℝ) (as bs : FieldChart)
    (ha : FieldCorrect D lo hi A as) (hb : FieldCorrect D lo hi B bs) :
    FieldCorrect D lo hi (fun x => A x+B x) (fieldAdd as bs) := by
  refine ⟨?_,?_⟩
  · simp only [fieldAdd,FrozenForm.overlayAdd_emit]
    exact HeadCompile.Run.partition_overlay addForms lo.value hi.value _ _ ha.1 hb.1
  · intro r hr x hx
    have hr' : FrozenForm.emit D r∈HeadCompile.Run.overlay addForms
        (as.map (FrozenForm.emit D)) (bs.map (FrozenForm.emit D)) := by
      rw [← FrozenForm.overlayAdd_emit]
      exact List.mem_map.mpr ⟨r,hr,rfl⟩
    obtain ⟨a,ha',b,hb',hov⟩ := HeadCompile.Run.overlay_sound addForms _ _ (FrozenForm.emit D r) hr'
    have hv := HeadCompile.Run.overlap_active addForms a b (FrozenForm.emit D r) hov x hx
    obtain ⟨a',haSource,haeq⟩ := List.mem_map.mp ha'
    obtain ⟨b',hbSource,hbeq⟩ := List.mem_map.mp hb'
    subst a
    subst b
    change formValue (FrozenForm.emit D r).value x=_
    rw [hv.2.2,formValue_add]
    change formValue (a'.value.payload D) x+formValue (b'.value.payload D) x=_
    rw [ha.2 a' haSource x hv.1,hb.2 b' hbSource x hv.2.1]

private theorem fieldExtrema_correct (D : ℕ) (hD : 0<D) (lo hi : NativePoint)
    (isMin : Bool) (A B : ℝ → ℝ) (as bs : FieldChart)
    (ha : FieldCorrect D lo hi A as) (hb : FieldCorrect D lo hi B bs) :
    FieldCorrect D lo hi (fun x => if isMin then Min.min (A x) (B x) else Max.max (A x) (B x))
      (FrozenForm.extrema isMin as bs) := by
  refine ⟨?_,?_⟩
  · simp only [FrozenForm.extrema_emit D hD]
    exact HeadCompile.extrema_partition isMin lo.value hi.value _ _ ha.1 hb.1
  · intro r hr x hx
    have hr' : FrozenForm.emit D r∈HeadCompile.extrema isMin
        (as.map (FrozenForm.emit D)) (bs.map (FrozenForm.emit D)) := by
      rw [← FrozenForm.extrema_emit D hD]
      exact List.mem_map.mpr ⟨r,hr,rfl⟩
    apply HeadCompile.extrema_sound isMin _ _ (A x) (B x) x _ _ (FrozenForm.emit D r) hr' hx
    · intro p hp hpx
      obtain ⟨p',hp',rfl⟩ := List.mem_map.mp hp
      exact ha.2 p' hp' x hpx
    · intro p hp hpx
      obtain ⟨p',hp',rfl⟩ := List.mem_map.mp hp
      exact hb.2 p' hp' x hpx

private theorem chartPartition_map_iff {α β : Type} (f : α → β) (lo hi : ℚ)
    (rs : List (HeadCompile.Run α)) :
    HeadCompile.Run.Partition lo hi (rs.map (HeadCompile.Run.map f)) ↔
      HeadCompile.Run.Partition lo hi rs := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · simpa only [HeadCompile.Run.Ordered,List.pairwise_map,HeadCompile.Run.map] using h.ordered
    · intro r hr
      exact h.bounds (HeadCompile.Run.map f r) (List.mem_map.mpr ⟨r,hr,rfl⟩)
    · filter_upwards [h.covers] with x hx hw
      obtain ⟨r,hr,hx⟩ := hx hw
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      exact ⟨a,ha,hx⟩
  · exact HeadCompile.Run.partition_map f lo hi rs

private theorem fieldMap_correct (D : ℕ) (lo hi : NativePoint) (F G : ℝ → ℝ) (chart : FieldChart)
    (f : FrozenForm → FrozenForm)
    (hf : ∀ a : FrozenForm, ∀ x : ℝ, formValue ((f a).payload D) x=G (formValue (a.payload D) x))
    (h : FieldCorrect D lo hi F chart) :
    FieldCorrect D lo hi (fun x => G (F x)) (chart.map (NativeRun.map f)) := by
  have hold : ((chart.map NativeRun.emit).map (HeadCompile.Run.map (FrozenForm.payload D)))=
      chart.map (FrozenForm.emit D) := by
    rw [List.map_map]
    rfl
  have hraw := (chartPartition_map_iff (FrozenForm.payload D) lo.value hi.value
    (chart.map NativeRun.emit)).mp (by rw [hold]; exact h.1)
  refine ⟨?_,?_⟩
  · have hmap := HeadCompile.Run.partition_map f lo.value hi.value _ hraw
    have hfinal := HeadCompile.Run.partition_map (FrozenForm.payload D) lo.value hi.value _ hmap
    simpa only [List.map_map,Function.comp_def,HeadCompile.Run.map,NativeRun.map,NativeRun.emit,
      FrozenForm.emit] using hfinal
  · intro r hr x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    change formValue ((f a.value).payload D) x=_
    rw [hf,h.2 a ha x hx]

private theorem fieldNeg_correct (D : ℕ) (lo hi : NativePoint) (F : ℝ → ℝ) (chart : FieldChart)
    (h : FieldCorrect D lo hi F chart) : FieldCorrect D lo hi (fun x => -F x) (fieldNeg chart) := by
  apply fieldMap_correct D lo hi F Neg.neg chart FrozenForm.neg _ h
  intro a x
  rw [FrozenForm.neg_payload,formValue_scale]
  simp

private theorem FrozenForm.scaleInt_payload (D : ℕ) (z : ℤ) (f : FrozenForm) :
    (f.scaleInt z).payload D=scaleForm (z:ℚ) (f.payload D) := by
  simp only [FrozenForm.scaleInt,FrozenForm.payload,scaleForm,Int.cast_mul,mul_div_assoc]

private theorem fieldScale_correct (D : ℕ) (lo hi : NativePoint) (z : ℤ)
    (F : ℝ → ℝ) (chart : FieldChart) (h : FieldCorrect D lo hi F chart) :
    FieldCorrect D lo hi (fun x => (z:ℝ)*F x) (fieldScale z chart) := by
  apply fieldMap_correct D lo hi F (fun y => (z:ℝ)*y) chart (FrozenForm.scaleInt z) _ h
  intro a x
  rw [FrozenForm.scaleInt_payload,formValue_scale]
  simp only [Rat.cast_intCast]

private theorem fieldSub_correct (D : ℕ) (lo hi : NativePoint) (A B : ℝ → ℝ) (as bs : FieldChart)
    (ha : FieldCorrect D lo hi A as) (hb : FieldCorrect D lo hi B bs) :
    FieldCorrect D lo hi (fun x => A x-B x) (fieldSub as bs) := by
  simpa only [fieldSub,sub_eq_add_neg] using
    fieldAdd_correct D lo hi A (fun x => -B x) as (fieldNeg bs) ha (fieldNeg_correct D lo hi B bs hb)

private theorem fieldMax_correct (D : ℕ) (hD : 0<D) (lo hi : NativePoint) (A B : ℝ → ℝ)
    (as bs : FieldChart) (ha : FieldCorrect D lo hi A as) (hb : FieldCorrect D lo hi B bs) :
    FieldCorrect D lo hi (fun x => Max.max (A x) (B x)) (fieldMax as bs) :=
  fieldExtrema_correct D hD lo hi false A B as bs ha hb

private theorem fieldMin_correct (D : ℕ) (hD : 0<D) (lo hi : NativePoint) (A B : ℝ → ℝ)
    (as bs : FieldChart) (ha : FieldCorrect D lo hi A as) (hb : FieldCorrect D lo hi B bs) :
    FieldCorrect D lo hi (fun x => Min.min (A x) (B x)) (fieldMin as bs) :=
  fieldExtrema_correct D hD lo hi true A B as bs ha hb

private structure PivotFloorSlots where
  principal : ℕ
  delta : ℕ
  sector : Option ℕ
  tail : Option ℕ
  stop : Option ℕ

private def preparePivotFloorSlots (s g gh : ℚ) (hasHalf hasFold hasAlternating : Bool)
    (pool : FloorPool) : PivotFloorSlots × FloorPool :=
  let (principal,pool) := internFloor (AffineOperand.make true 0 (1+g)) pool
  let (delta,pool) := internFloor (AffineOperand.make true (1/2) s) pool
  let (sector,pool) := if hasHalf then
      let (i,pool) := internFloor (AffineOperand.make true (1/2) (g-gh)) pool
      (some i,pool)
    else (none,pool)
  let (tail,pool) := if hasFold then
      let (i,pool) := internFloor (AffineOperand.make true 0 (2*s)) pool
      (some i,pool)
    else (none,pool)
  let (stop,pool) := if hasAlternating then
      let (i,pool) := internFloor (AffineOperand.make true 0 (1+g+2*s)) pool
      (some i,pool)
    else (none,pool)
  (⟨principal,delta,sector,tail,stop⟩,pool)

private def indexLiteral (z : ℤ) : IProgram := .coefficient ⟨z,0,0,0⟩
private def currentIndex : IProgram := .coefficient ⟨0,1,0,0⟩

private def principalPeriodCode (slots : PivotFloorSlots) : IProgram :=
  .add (.field slots.principal) (indexLiteral 1)

private def alternatingPeriodCode : IProgram := .add currentIndex (indexLiteral 2)

private def foldedPeriodCode (slots : PivotFloorSlots) : Option IProgram := do
  let i ← slots.tail
  pure (.add currentIndex (.add (.field i) (.neg (.mod (.field i) 2))))

private structure TypedPivotHeader where
  constants : PivotConstants
  slots : PivotFloorSlots
  principalCode : IProgram
  totalCode : IProgram
  degreeOne : Bool
  hasHalf : Bool

private def TypedPivotHeader.band (header : TypedPivotHeader) (env : List ℤ) (values : ℕ → ℤ) : PivotBand :=
  let principal := header.principalCode.eval env values
  let total := header.totalCode.eval (principal::env) values
  let sector := match header.slots.sector with | none => 0 | some i => values i
  ⟨principal,total,values header.slots.delta,sector,header.degreeOne,header.hasHalf⟩

private structure PreparedPivotFields where
  band : PivotBand
  fields : ShapeFields × List TagFields

private def TypedPivotHeader.prepare (header : TypedPivotHeader) (env : List ℤ)
    (values : ℕ → ℤ) (lo hi : NativePoint) : PreparedPivotFields :=
  let band := header.band env values
  ⟨band,pivotFields header.constants band lo hi⟩

private def TypedPivotHeader.consume (header : TypedPivotHeader) (lo hi : NativePoint)
    (prepared : PreparedPivotFields) : FieldChart :=
  consumePivotFields header.constants prepared.band lo hi prepared.fields

private theorem preparePivotFloorSlots_coherent (s g gh : ℚ) (hasHalf hasFold hasAlternating : Bool)
    (pool : FloorPool) (hp : pool.Coherent) :
    (preparePivotFloorSlots s g gh hasHalf hasFold hasAlternating pool).2.Coherent := by
  have hprincipal := internFloor_coherent (AffineOperand.make true 0 (1+g))
    (AffineOperand.make_coherent _ _ _) pool hp
  have hdelta := internFloor_coherent (AffineOperand.make true (1/2) s)
    (AffineOperand.make_coherent _ _ _) _ hprincipal
  unfold preparePivotFloorSlots
  cases hasHalf <;> cases hasFold <;> cases hasAlternating <;>
    simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals
    repeat first
      | assumption
      | apply internFloor_coherent _ (AffineOperand.make_coherent _ _ _)

private theorem fieldZero_correct (D : ℕ) (lo hi : NativePoint) :
    FieldCorrect D lo hi (fun _ => 0) (fieldLine lo hi 0 0) := by
  simpa only [FrozenForm.payload,formValue,Int.cast_zero,zero_div,Rat.cast_zero,zero_mul,zero_add] using
    fieldLine_correct D lo hi 0 0

private theorem fieldWidth_correct (D : ℕ) (hD : 0<D) (lo hi : NativePoint) (A B : ℝ → ℝ)
    (as bs : FieldChart) (ha : FieldCorrect D lo hi A as) (hb : FieldCorrect D lo hi B bs) :
    FieldCorrect D lo hi (fun x => Max.max 0 (B x-A x)) (fieldWidth lo hi as bs) :=
  fieldMax_correct D hD lo hi (fun _ => 0) (fun x => B x-A x) _ _
    (fieldZero_correct D lo hi) (fieldSub_correct D lo hi B A bs as hb ha)

private theorem fieldAbs_correct (D : ℕ) (hD : 0<D) (lo hi : NativePoint) (A : ℝ → ℝ)
    (as : FieldChart) (ha : FieldCorrect D lo hi A as) :
    FieldCorrect D lo hi (fun x => |A x|) (fieldAbs as) := by
  simpa only [fieldAbs,abs_eq_max_neg] using
    fieldMax_correct D hD lo hi A (fun x => -A x) as (fieldNeg as) ha (fieldNeg_correct D lo hi A as ha)

private noncomputable def lineValue (D : ℕ) (u v : ℤ) (x : ℝ) : ℝ :=
  formValue ((⟨u,v⟩ : FrozenForm).payload D) x

private structure ShapeValue where
  mass : ℝ
  delta : ℝ
  exception : ℝ
  exceptionPrime : ℝ
  shared : ℝ

private noncomputable def shapeValue (D : ℕ) (c : PivotConstants) (band : PivotBand) (x : ℝ) : ShapeValue :=
  let unit := lineValue D 0 c.unit x
  let move := lineValue D c.move 0 x
  let principal := lineValue D (2*c.principalHalf) 0 x
  let finish := lineValue D (2*c.foldHalf) 0 x
  let halfLeft := lineValue D (-c.principalHalf)
    (if band.degreeOne then c.unit else band.principal*c.halfUnit) x
  let halfRight := lineValue D c.foldHalf
    (if band.degreeOne then -c.unit else -band.total*c.halfUnit) x
  let mass := move+(if band.degreeOne then |halfLeft| else halfLeft)+|halfRight|
  let delta := |lineValue D c.suffix (-band.delta*c.unit) x|
  let exception := if band.degreeOne then
      Max.max 0 (unit-Max.max 0 (lineValue D (2*c.foldHalf) (-c.unit) x)) else 0
  let exceptionPrime := if band.degreeOne then
      Max.max 0 (Min.min unit finish-Max.max 0 (Max.max move (lineValue D (2*c.foldHalf) (-c.unit) x))) else 0
  let shared := if band.degreeOne then
      Max.max 0 (Min.min unit (Min.min principal finish)-
        Max.max move (Max.max 0 (Max.max (lineValue D (2*c.principalHalf) (-c.unit) x)
          (lineValue D (2*c.foldHalf) (-c.unit) x)))) else 0
  ⟨mass,delta,exception,exceptionPrime,shared⟩

private def ShapeCorrect (D : ℕ) (c : PivotConstants) (band : PivotBand) (lo hi : NativePoint)
    (shape : ShapeFields) : Prop :=
  FieldCorrect D lo hi (fun x => (shapeValue D c band x).mass) shape.mass ∧
  FieldCorrect D lo hi (fun x => (shapeValue D c band x).delta) shape.delta ∧
  FieldCorrect D lo hi (fun x => (shapeValue D c band x).exception) shape.exception ∧
  FieldCorrect D lo hi (fun x => (shapeValue D c band x).exceptionPrime) shape.exceptionPrime ∧
  FieldCorrect D lo hi (fun x => (shapeValue D c band x).shared) shape.shared

private theorem FieldCorrect.congr_value (D : ℕ) (lo hi : NativePoint) (A B : ℝ → ℝ)
    (chart : FieldChart) (h : ∀ x, A x=B x) (ha : FieldCorrect D lo hi A chart) :
    FieldCorrect D lo hi B chart :=
  ⟨ha.1,fun r hr x hx => (ha.2 r hr x hx).trans (h x)⟩

private theorem shapeFields_correct (D : ℕ) (hD : 0<D) (c : PivotConstants) (band : PivotBand)
    (lo hi : NativePoint) : ShapeCorrect D c band lo hi (shapeFields c band lo hi) := by
  have hline (u v : ℤ) : FieldCorrect D lo hi (lineValue D u v) (fieldLine lo hi u v) :=
    fieldLine_correct D lo hi u v
  have hmass : FieldCorrect D lo hi
      (fun x => lineValue D c.move 0 x+
        ((if band.degreeOne then |lineValue D (-c.principalHalf)
          (if band.degreeOne then c.unit else band.principal*c.halfUnit) x|
          else lineValue D (-c.principalHalf)
            (if band.degreeOne then c.unit else band.principal*c.halfUnit) x)+
        |lineValue D c.foldHalf (if band.degreeOne then -c.unit else -band.total*c.halfUnit) x|))
      (shapeFields c band lo hi).mass := by
    unfold shapeFields
    apply fieldAdd_correct
    · exact hline _ _
    · apply fieldAdd_correct
      · cases hd : band.degreeOne <;> simp only [hd,Bool.false_eq_true,ite_false,ite_true]
        · exact hline _ _
        · exact fieldAbs_correct D hD lo hi _ _ (hline _ _)
      · exact fieldAbs_correct D hD lo hi _ _ (hline _ _)
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply FieldCorrect.congr_value D lo hi _ _ _ _ hmass
    intro x
    simp only [shapeValue]
    ring
  all_goals
    cases hd : band.degreeOne <;>
      simp only [ShapeCorrect,shapeFields,shapeValue,hd,Bool.false_eq_true,ite_false,ite_true]
    all_goals
      repeat first
        | exact fieldZero_correct D lo hi
        | exact hline _ _
        | apply fieldWidth_correct D hD
        | apply fieldAbs_correct D hD
        | apply fieldMax_correct D hD
        | apply fieldMin_correct D hD

private structure TagValue where
  lower : ℝ
  upper : ℝ
  width : ℝ
  complement : ℝ
  lowerHalf : ℝ
  upperHalf : ℝ

private noncomputable def tagValue (D : ℕ) (c : PivotConstants) (band : PivotBand) (j : ℤ) (x : ℝ) : TagValue :=
  let unit := lineValue D 0 c.unit x
  let move := lineValue D c.move 0 x
  let principal := 2*c.principalHalf
  let finish := 2*c.foldHalf
  let C := if band.degreeOne then j else if j<band.principal then band.principal-1 else band.principal
  let T := if band.degreeOne then j+1 else if j<band.principal then band.total
    else if j<band.total then band.total-1 else band.total+1
  let lower := Max.max move (Max.max 0 (Max.max
    (lineValue D principal (-C*c.unit) x) (lineValue D finish (-T*c.unit) x)))
  let upper := Min.min unit (Min.min
    (lineValue D principal ((1-C)*c.unit) x) (lineValue D finish ((1-T)*c.unit) x))
  let width := Max.max 0 (upper-lower)
  let presenceUpper := if j<band.principal then principal else finish
  let occupied := Max.max 0 (Min.min (lineValue D presenceUpper 0 x)
      (lineValue D 0 ((j+1)*c.unit) x)-Max.max move (lineValue D 0 (j*c.unit) x))
  let presence := if j<band.principal then unit-occupied
    else if j<band.total then unit-occupied else occupied
  let seam := lineValue D c.halfGap (c.halfUnit-band.sector*c.unit) x
  let lowerHalf := if band.hasHalf then Max.max 0 (Min.min upper seam-lower) else width
  let upperHalf := if band.hasHalf then Max.max 0 (upper-Max.max lower seam) else 0
  ⟨lower,upper,width,presence-width,lowerHalf,upperHalf⟩

private def TagCorrect (D : ℕ) (c : PivotConstants) (band : PivotBand) (j : ℤ)
    (lo hi : NativePoint) (tag : TagFields) : Prop :=
  tag.period=j ∧
  FieldCorrect D lo hi (fun x => (tagValue D c band j x).lower) tag.lower ∧
  FieldCorrect D lo hi (fun x => (tagValue D c band j x).upper) tag.upper ∧
  FieldCorrect D lo hi (fun x => (tagValue D c band j x).width) tag.width ∧
  FieldCorrect D lo hi (fun x => (tagValue D c band j x).complement) tag.complement ∧
  FieldCorrect D lo hi (fun x => (tagValue D c band j x).lowerHalf) tag.lowerHalf ∧
  FieldCorrect D lo hi (fun x => (tagValue D c band j x).upperHalf) tag.upperHalf

private theorem tagFields_correct (D : ℕ) (hD : 0<D) (c : PivotConstants) (band : PivotBand) (j : ℤ)
    (lo hi : NativePoint) : TagCorrect D c band j lo hi (tagFields c band j lo hi) := by
  have hline (u v : ℤ) : FieldCorrect D lo hi (lineValue D u v) (fieldLine lo hi u v) :=
    fieldLine_correct D lo hi u v
  have hlower : FieldCorrect D lo hi (fun x => (tagValue D c band j x).lower)
      (tagFields c band j lo hi).lower := by
    simp only [tagFields,tagValue]
    repeat first
      | exact fieldZero_correct D lo hi
      | exact hline _ _
      | apply fieldMax_correct D hD
  have hupper : FieldCorrect D lo hi (fun x => (tagValue D c band j x).upper)
      (tagFields c band j lo hi).upper := by
    simp only [tagFields,tagValue]
    repeat first | exact hline _ _ | apply fieldMin_correct D hD
  have hwidth : FieldCorrect D lo hi (fun x => (tagValue D c band j x).width)
      (tagFields c band j lo hi).width :=
    fieldWidth_correct D hD lo hi _ _ _ _ hlower hupper
  refine ⟨rfl,hlower,hupper,hwidth,?_,?_,?_⟩
  · simp only [tagFields,tagValue]
    apply fieldSub_correct
    · by_cases hk : j<band.principal
      · simp only [hk,ite_true]
        repeat first
          | exact fieldZero_correct D lo hi
          | exact hline _ _
          | apply fieldSub_correct
          | apply fieldWidth_correct D hD
          | apply fieldMax_correct D hD
          | apply fieldMin_correct D hD
      · by_cases ht : j<band.total
        all_goals
          simp only [hk,ht,ite_false,ite_true]
          repeat first
            | exact fieldZero_correct D lo hi
            | exact hline _ _
            | apply fieldSub_correct
            | apply fieldWidth_correct D hD
            | apply fieldMax_correct D hD
            | apply fieldMin_correct D hD
    · exact hwidth
  · cases hh : band.hasHalf <;> simp only [tagFields,tagValue,hh,Bool.false_eq_true,ite_false,ite_true]
    · exact hwidth
    · apply fieldWidth_correct D hD
      · exact hlower
      · exact fieldMin_correct D hD lo hi _ _ _ _ hupper (hline _ _)
  · cases hh : band.hasHalf <;> simp only [tagFields,tagValue,hh,Bool.false_eq_true,ite_false,ite_true]
    · exact fieldZero_correct D lo hi
    · apply fieldWidth_correct D hD
      · exact fieldMax_correct D hD lo hi _ _ _ _ hlower (hline _ _)
      · exact hupper

private noncomputable def tagGainValue (band : PivotBand) (j : ℤ) (shape : ShapeValue) (tag : TagValue) : ℝ :=
  let exceptional := band.degreeOne && j==1
  let f := if exceptional then shape.exception else 0
  let f' := if exceptional then shape.exceptionPrime else 0
  let common := (((2:ℤ):ℝ)*tag.width+tag.complement-shape.mass)+f
  let solo := tag.width+f'
  if band.hasHalf then Max.max solo (Max.max (common-tag.lowerHalf) (common-tag.upperHalf))
  else Max.max solo common

private theorem tagGainFields_correct (D : ℕ) (hD : 0<D) (c : PivotConstants) (band : PivotBand) (j : ℤ)
    (lo hi : NativePoint) (shape : ShapeFields) (tag : TagFields)
    (hs : ShapeCorrect D c band lo hi shape) (ht : TagCorrect D c band j lo hi tag) :
    FieldCorrect D lo hi (fun x => tagGainValue band j (shapeValue D c band x) (tagValue D c band j x))
      (tagGainFields band shape tag lo hi) := by
  have hcommon : FieldCorrect D lo hi
      (fun x => (((2:ℤ):ℝ)*(tagValue D c band j x).width+
        (tagValue D c band j x).complement-(shapeValue D c band x).mass)+
        (if band.degreeOne && j==1 then (shapeValue D c band x).exception else 0))
      (fieldAdd (fieldSub (fieldAdd (fieldScale 2 tag.width) tag.complement) shape.mass)
        (if band.degreeOne && j==1 then shape.exception else fieldLine lo hi 0 0)) := by
    apply fieldAdd_correct
    · exact fieldSub_correct D lo hi _ _ _ _
        (fieldAdd_correct D lo hi _ _ _ _ (fieldScale_correct D lo hi 2 _ _ ht.2.2.2.1) ht.2.2.2.2.1) hs.1
    · cases he : band.degreeOne && j==1 <;> simp only [he,Bool.false_eq_true,ite_false,ite_true]
      · exact fieldZero_correct D lo hi
      · exact hs.2.2.1
  have hsolo : FieldCorrect D lo hi
      (fun x => (tagValue D c band j x).width+
        (if band.degreeOne && j==1 then (shapeValue D c band x).exceptionPrime else 0))
      (fieldAdd tag.width (if band.degreeOne && j==1 then shape.exceptionPrime else fieldLine lo hi 0 0)) := by
    apply fieldAdd_correct
    · exact ht.2.2.2.1
    · cases he : band.degreeOne && j==1 <;> simp only [he,Bool.false_eq_true,ite_false,ite_true]
      · exact fieldZero_correct D lo hi
      · exact hs.2.2.2.1
  simp only [tagGainFields,tagGainValue,ht.1]
  cases hh : band.hasHalf <;> simp only [hh,Bool.false_eq_true,ite_false,ite_true]
  · exact fieldMax_correct D hD lo hi _ _ _ _ hsolo hcommon
  · apply fieldMax_correct D hD
    · exact hsolo
    · exact fieldMax_correct D hD lo hi _ _ _ _
        (fieldSub_correct D lo hi _ _ _ _ hcommon ht.2.2.2.2.2.1)
        (fieldSub_correct D lo hi _ _ _ _ hcommon ht.2.2.2.2.2.2)

private structure GainFields where
  period : ℤ
  solo : FieldChart
  common : FieldChart
  lowerHalf : FieldChart
  upperHalf : FieldChart
  hasHalf : Bool

private def prepareGainFields (band : PivotBand) (shape : ShapeFields) (tag : TagFields)
    (lo hi : NativePoint) : GainFields :=
  let exceptional := band.degreeOne && tag.period==1
  let f := if exceptional then shape.exception else fieldLine lo hi 0 0
  let f' := if exceptional then shape.exceptionPrime else fieldLine lo hi 0 0
  let common := fieldAdd (fieldSub (fieldAdd (fieldScale 2 tag.width) tag.complement) shape.mass) f
  ⟨tag.period,fieldAdd tag.width f',common,tag.lowerHalf,tag.upperHalf,band.hasHalf⟩

private def consumeGainFields (gain : GainFields) : FieldChart :=
  if gain.hasHalf then
    fieldMax gain.solo (fieldMax (fieldSub gain.common gain.lowerHalf) (fieldSub gain.common gain.upperHalf))
  else fieldMax gain.solo gain.common

private theorem consumeGainFields_prepare (band : PivotBand) (shape : ShapeFields) (tag : TagFields)
    (lo hi : NativePoint) :
    consumeGainFields (prepareGainFields band shape tag lo hi)=tagGainFields band shape tag lo hi := by
  rfl

private structure CachedPivotFields where
  shape : ShapeFields
  tags : List TagFields
  gains : List GainFields

private def cachePivotFields (band : PivotBand) (lo hi : NativePoint)
    (fields : ShapeFields × List TagFields) : CachedPivotFields :=
  ⟨fields.1,fields.2,fields.2.map (fun tag => prepareGainFields band fields.1 tag lo hi)⟩

private def consumeCachedPivotFields (c : PivotConstants) (lo hi : NativePoint)
    (fields : CachedPivotFields) : FieldChart :=
  let seed := fieldAdd fields.shape.delta fields.shape.shared
  let gain := fields.gains.foldl (fun acc g => fieldMax acc (consumeGainFields g)) seed
  fieldMin (fieldLine lo hi 0 0) (fieldAdd gain (fieldLine lo hi c.debit 0))

private theorem consumeCachedPivotFields_prepare (c : PivotConstants) (band : PivotBand)
    (lo hi : NativePoint) (fields : ShapeFields × List TagFields) :
    consumeCachedPivotFields c lo hi (cachePivotFields band lo hi fields)=
      consumePivotFields c band lo hi fields := by
  simp only [consumeCachedPivotFields,cachePivotFields,consumePivotFields,List.foldl_map,
    consumeGainFields_prepare]

private structure CachedTypedPivotFields where
  band : PivotBand
  fields : CachedPivotFields

private def TypedPivotHeader.prepareCached (header : TypedPivotHeader) (env : List ℤ)
    (values : ℕ → ℤ) (lo hi : NativePoint) : CachedTypedPivotFields :=
  let band := header.band env values
  let fields := pivotFields header.constants band lo hi
  ⟨band,cachePivotFields band lo hi fields⟩

private def TypedPivotHeader.consumeCached (header : TypedPivotHeader) (lo hi : NativePoint)
    (prepared : CachedTypedPivotFields) : FieldChart :=
  consumeCachedPivotFields header.constants lo hi prepared.fields

private theorem TypedPivotHeader.consumeCached_prepare (header : TypedPivotHeader) (env : List ℤ)
    (values : ℕ → ℤ) (lo hi : NativePoint) :
    header.consumeCached lo hi (header.prepareCached env values lo hi)=
      header.consume lo hi (header.prepare env values lo hi) := by
  exact consumeCachedPivotFields_prepare header.constants (header.band env values) lo hi _

private theorem fieldFoldMax_correct {ι : Type} (D : ℕ) (hD : 0<D) (lo hi : NativePoint)
    (keys : List ι) (parts : ι → FieldChart) (values : ι → ℝ → ℝ)
    (F : ℝ → ℝ) (acc : FieldChart) (hacc : FieldCorrect D lo hi F acc)
    (hparts : ∀ k∈keys, FieldCorrect D lo hi (values k) (parts k)) :
    FieldCorrect D lo hi
      (fun x => keys.foldl (fun a k => Max.max a (values k x)) (F x))
      (keys.foldl (fun a k => fieldMax a (parts k)) acc) := by
  induction keys generalizing F acc with
  | nil => exact hacc
  | cons k keys ih =>
      have hnew := fieldMax_correct D hD lo hi F (values k) acc (parts k) hacc (hparts k List.mem_cons_self)
      exact ih (fun x => Max.max (F x) (values k x)) (fieldMax acc (parts k)) hnew
        (fun a ha => hparts a (List.mem_cons_of_mem k ha))

private theorem uniquePeriodKeys_mem (keys : List ℤ) (j : ℤ) :
    j∈uniquePeriodKeys keys ↔ j∈keys := by
  have h (xs seen : List ℤ) :
      j∈xs.foldl (fun seen k => if seen.contains k then seen else seen++[k]) seen ↔
        j∈seen ∨ j∈xs := by
    induction xs generalizing seen with
    | nil => simp
    | cons k xs ih =>
        simp only [List.foldl_cons]
        by_cases hk : seen.contains k=true
        · simp only [hk,ite_true,ih,List.mem_cons]
          have hkMem : k∈seen := List.contains_iff_mem.mp hk
          constructor
          · intro hj
            rcases hj with hj | hj
            · exact Or.inl hj
            · exact Or.inr (Or.inr hj)
          · intro hj
            rcases hj with hj | rfl | hj
            · exact Or.inl hj
            · exact Or.inl hkMem
            · exact Or.inr hj
        · simp only [hk,Bool.false_eq_true,ite_false,ih,List.mem_append,
            List.mem_singleton,List.mem_cons]
          tauto
  simpa only [uniquePeriodKeys,List.not_mem_nil,false_or] using h keys []

private theorem foldMax_le (keys : List ℤ) (value : ℤ → ℝ) (seed upper : ℝ) :
    keys.foldl (fun a k => Max.max a (value k)) seed≤upper ↔
      seed≤upper ∧ ∀ k∈keys, value k≤upper := by
  induction keys generalizing seed with
  | nil => simp
  | cons k keys ih =>
      simp only [List.foldl_cons,ih,max_le_iff,List.forall_mem_cons,and_assoc]

private theorem foldMax_unique (keys : List ℤ) (value : ℤ → ℝ) (seed : ℝ) :
    (uniquePeriodKeys keys).foldl (fun a k => Max.max a (value k)) seed=
      keys.foldl (fun a k => Max.max a (value k)) seed := by
  apply le_antisymm
  · apply (foldMax_le _ _ _ _).mpr
    have h := (foldMax_le keys value seed _).mp (le_refl (keys.foldl (fun a k => Max.max a (value k)) seed))
    exact ⟨h.1,fun k hk => h.2 k ((uniquePeriodKeys_mem keys k).mp hk)⟩
  · apply (foldMax_le _ _ _ _).mpr
    have h := (foldMax_le (uniquePeriodKeys keys) value seed _).mp
      (le_refl ((uniquePeriodKeys keys).foldl (fun a k => Max.max a (value k)) seed))
    exact ⟨h.1,fun k hk => h.2 k ((uniquePeriodKeys_mem keys k).mpr hk)⟩

private noncomputable def pivotValue (D : ℕ) (c : PivotConstants) (band : PivotBand) (x : ℝ) : ℝ :=
  let shape := shapeValue D c band x
  let gain := (periodKeys band).foldl
    (fun a j => Max.max a (tagGainValue band j shape (tagValue D c band j x)))
    (shape.delta+shape.shared)
  Min.min 0 (gain+lineValue D c.debit 0 x)

private theorem pivotFields_correct (D : ℕ) (hD : 0<D) (c : PivotConstants) (band : PivotBand)
    (lo hi : NativePoint) :
    FieldCorrect D lo hi (pivotValue D c band)
      (consumePivotFields c band lo hi (pivotFields c band lo hi)) := by
  have hs := shapeFields_correct D hD c band lo hi
  have hseed := fieldAdd_correct D lo hi _ _ _ _ hs.2.1 hs.2.2.2.2
  have hparts (j : ℤ) : FieldCorrect D lo hi
      (fun x => tagGainValue band j (shapeValue D c band x) (tagValue D c band j x))
      (tagGainFields band (shapeFields c band lo hi) (tagFields c band j lo hi) lo hi) :=
    tagGainFields_correct D hD c band j lo hi _ _ hs (tagFields_correct D hD c band j lo hi)
  have hfold := fieldFoldMax_correct D hD lo hi (uniquePeriodKeys (periodKeys band))
    (fun j => tagGainFields band (shapeFields c band lo hi) (tagFields c band j lo hi) lo hi)
    (fun j x => tagGainValue band j (shapeValue D c band x) (tagValue D c band j x)) _ _ hseed
    (fun j _ => hparts j)
  have hsum := fieldAdd_correct D lo hi _ _ _ _ hfold (fieldLine_correct D lo hi c.debit 0)
  have hout := fieldMin_correct D hD lo hi _ _ _ _ (fieldZero_correct D lo hi) hsum
  unfold pivotValue
  simpa only [consumePivotFields,pivotFields,List.foldl_map,
    foldMax_unique,lineValue] using hout

private theorem TypedPivotHeader.consumeCached_correct (D : ℕ) (hD : 0<D) (header : TypedPivotHeader)
    (env : List ℤ) (values : ℕ → ℤ) (lo hi : NativePoint) :
    FieldCorrect D lo hi (pivotValue D header.constants (header.band env values))
      (header.consumeCached lo hi (header.prepareCached env values lo hi)) := by
  rw [TypedPivotHeader.consumeCached_prepare]
  exact pivotFields_correct D hD header.constants (header.band env values) lo hi

private theorem forms_eq_of_two_samples (a b : Form) (p q : ℚ) (hpq : p≠q)
    (hp : HeadCompile.formQ a p=HeadCompile.formQ b p)
    (hq : HeadCompile.formQ a q=HeadCompile.formQ b q) : a=b := by
  simp only [HeadCompile.formQ] at hp hq
  have hprod : (a.v-b.v)*(p-q)=0 := by nlinarith
  have hv : a.v=b.v := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hpq))
  have hu : a.u=b.u := by rw [hv] at hp; linarith
  cases a
  cases b
  congr 1

private theorem formValue_rat (f : Form) (q : ℚ) :
    formValue f (q:ℝ)=(HeadCompile.formQ f q : ℝ) := by
  simp only [formValue,HeadCompile.formQ,Rat.cast_add,Rat.cast_mul]

/- Proof-only transfer. The reference compiler is never called by an evaluated
   Native function. Two interior rational samples identify the affine piece. -/
private theorem correct_of_rational (E : GExpr) (env : List ℤ) (lo hi : ℚ) (hlo : 0<lo)
    (rs : List (HeadCompile.Run Form)) (hpart : HeadCompile.Run.Partition lo hi rs)
    (hrat : ∀ q : ℚ, 0<q → ∀ r∈rs, r.Active (q:ℝ) →
      formValue r.value (q:ℝ)=E.contAt env (q:ℝ)) :
    GExpr.ChartCompile.Correct E env lo hi rs := by
  have href := HeadCompile.compileAt_partition E env lo hi hlo
  refine ⟨hpart,?_⟩
  filter_upwards [href.covers] with x hcover
  intro r hr hx
  have hw := hpart.active r hr x hx
  obtain ⟨s,hs,hsx⟩ := hcover hw
  let L : ℚ := Max.max r.lower s.lower
  let H : ℚ := Min.min r.upper s.upper
  have hL : (L:ℝ)<x := by
    rcases le_total r.lower s.lower with h | h
    · simpa only [L,max_eq_right h] using hsx.1
    · simpa only [L,max_eq_left h] using hx.1
  have hH : x<(H:ℝ) := by
    rcases le_total r.upper s.upper with h | h
    · simpa only [H,min_eq_left h] using hx.2
    · simpa only [H,min_eq_right h] using hsx.2
  have hLH : L<H := Rat.cast_lt.mp (hL.trans hH)
  let p : ℚ := (2*L+H)/3
  let q : ℚ := (L+2*H)/3
  have hLp : L<p := by dsimp [p]; linarith
  have hpq : p<q := by dsimp [p,q]; linarith
  have hqH : q<H := by dsimp [q]; linarith
  have hpos (t : ℚ) (ht : L<t) : 0<t :=
    (hlo.trans_le ((hpart.bounds r hr).1.trans (le_max_left _ _))).trans ht
  have hractive (t : ℚ) (htl : L<t) (hth : t<H) : r.Active (t:ℝ) :=
    ⟨Rat.cast_lt.mpr ((le_max_left _ _).trans_lt htl),
      Rat.cast_lt.mpr (hth.trans_le (min_le_left _ _))⟩
  have hsactive (t : ℚ) (htl : L<t) (hth : t<H) : s.Active (t:ℝ) :=
    ⟨Rat.cast_lt.mpr ((le_max_right _ _).trans_lt htl),
      Rat.cast_lt.mpr (hth.trans_le (min_le_right _ _))⟩
  have heq (t : ℚ) (htl : L<t) (hth : t<H) :
      HeadCompile.formQ r.value t=HeadCompile.formQ s.value t := by
    have h1 := hrat t (hpos t htl) r hr (hractive t htl hth)
    have h2 := HeadCompile.compileAt_sound E env lo hi hlo s hs (t:ℝ) (hsactive t htl hth)
    have hcast : (HeadCompile.formQ r.value t : ℝ)=(HeadCompile.formQ s.value t : ℝ) := by
      simpa only [formValue_rat] using h1.trans h2.symm
    exact_mod_cast hcast
  have hforms := forms_eq_of_two_samples r.value s.value p q hpq.ne
    (heq p hLp (hpq.trans hqH)) (heq q (hLp.trans hpq) hqH)
  rw [hforms]
  exact HeadCompile.compileAt_sound E env lo hi hlo s hs x hsx

private def PivotConstants.Spec (D : ℕ) (c : PivotConstants) (s g gh debit : ℚ) : Prop :=
  (c.unit:ℚ)/D=1 ∧ (c.halfUnit:ℚ)/D=1/2 ∧ (c.move:ℚ)/D=g ∧
  (c.principalHalf:ℚ)/D=(1+g)/2 ∧ (c.foldHalf:ℚ)/D=(1+g+2*s)/2 ∧
  (c.suffix:ℚ)/D=s ∧ (c.halfGap:ℚ)/D=g-gh ∧ (c.debit:ℚ)/D=debit

private theorem preparePivotConstants?_sound (D : ℕ) (hD : 0<D)
    (s g gh debit : ℚ) (c : PivotConstants)
    (hc : preparePivotConstants? D s g gh debit=some c) : c.Spec D s g gh debit := by
  unfold preparePivotConstants? at hc
  cases h0 : scaledConstant? D 1 <;> simp only [h0,Option.bind_eq_bind',Option.bind_none,Option.bind_some,reduceCtorEq] at hc
  rename_i z0
  cases h1 : scaledConstant? D (1/2) <;> simp only [h1,Option.bind_eq_bind',Option.bind_none,Option.bind_some,reduceCtorEq] at hc
  rename_i z1
  cases h2 : scaledConstant? D g <;> simp only [h2,Option.bind_eq_bind',Option.bind_none,Option.bind_some,reduceCtorEq] at hc
  rename_i z2
  cases h3 : scaledConstant? D ((1+g)/2) <;> simp only [h3,Option.bind_eq_bind',Option.bind_none,Option.bind_some,reduceCtorEq] at hc
  rename_i z3
  cases h4 : scaledConstant? D ((1+g+2*s)/2) <;> simp only [h4,Option.bind_eq_bind',Option.bind_none,Option.bind_some,reduceCtorEq] at hc
  rename_i z4
  cases h5 : scaledConstant? D s <;> simp only [h5,Option.bind_eq_bind',Option.bind_none,Option.bind_some,reduceCtorEq] at hc
  rename_i z5
  cases h6 : scaledConstant? D (g-gh) <;> simp only [h6,Option.bind_eq_bind',Option.bind_none,Option.bind_some,reduceCtorEq] at hc
  rename_i z6
  cases h7 : scaledConstant? D debit <;> simp only [h7,Option.bind_eq_bind',Option.bind_none,Option.bind_some,reduceCtorEq] at hc
  rename_i z7
  have he := Option.some.inj hc
  subst c
  exact ⟨scaledConstant?_sound D hD 1 z0 h0,scaledConstant?_sound D hD (1/2) z1 h1,
    scaledConstant?_sound D hD g z2 h2,scaledConstant?_sound D hD ((1+g)/2) z3 h3,
    scaledConstant?_sound D hD ((1+g+2*s)/2) z4 h4,scaledConstant?_sound D hD s z5 h5,
    scaledConstant?_sound D hD (g-gh) z6 h6,scaledConstant?_sound D hD debit z7 h7⟩

/- Raw recipe fields are produced while reading the construction descriptor;
   the common denominator is supplied after scalar/header coefficient emission. -/
private structure PivotRecipe where
  suffix : ℚ
  move : ℚ
  halfMove : ℚ
  debit : ℚ
  slots : PivotFloorSlots
  principalCode : IProgram
  totalCode : IProgram
  degreeOne : Bool
  hasHalf : Bool

private def PivotRecipe.finalize? (recipe : PivotRecipe) (D : ℕ) : Option TypedPivotHeader := do
  let constants ← preparePivotConstants? D recipe.suffix recipe.move recipe.halfMove recipe.debit
  pure ⟨constants,recipe.slots,recipe.principalCode,recipe.totalCode,recipe.degreeOne,recipe.hasHalf⟩

private theorem PivotRecipe.finalize?_spec (recipe : PivotRecipe) (D : ℕ) (hD : 0<D)
    (header : TypedPivotHeader) (h : recipe.finalize? D=some header) :
    header.constants.Spec D recipe.suffix recipe.move recipe.halfMove recipe.debit ∧
      header.slots=recipe.slots ∧ header.principalCode=recipe.principalCode ∧
      header.totalCode=recipe.totalCode ∧ header.degreeOne=recipe.degreeOne ∧ header.hasHalf=recipe.hasHalf := by
  unfold PivotRecipe.finalize? at h
  cases hc : preparePivotConstants? D recipe.suffix recipe.move recipe.halfMove recipe.debit with
  | none => simp [hc] at h
  | some c =>
      have he : (⟨c,recipe.slots,recipe.principalCode,recipe.totalCode,recipe.degreeOne,recipe.hasHalf⟩ :
          TypedPivotHeader)=header := by simpa [hc] using h
      subst header
      exact ⟨preparePivotConstants?_sound D hD _ _ _ _ c hc,rfl,rfl,rfl,rfl,rfl⟩

private def includeConstantList (pool : FloorPool) (qs : List ℚ) : FloorPool :=
  qs.foldl (fun pool q => pool.includeCoeff (NativeCoeff.make q ⟨1,0,0,0⟩)) pool

private theorem includeConstantList_preserves_den (pool : FloorPool) (qs : List ℚ) :
    pool.denominator ∣ (includeConstantList pool qs).denominator := by
  induction qs generalizing pool with
  | nil => exact dvd_refl _
  | cons q qs ih =>
      exact (Nat.dvd_lcm_left pool.denominator q.den).trans
        (ih (pool.includeCoeff (NativeCoeff.make q ⟨1,0,0,0⟩)))

private theorem includeConstantList_den (pool : FloorPool) (qs : List ℚ) (q : ℚ) (hq : q∈qs) :
    q.den ∣ (includeConstantList pool qs).denominator := by
  induction qs generalizing pool with
  | nil => simp at hq
  | cons a qs ih =>
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (Nat.dvd_lcm_right pool.denominator q.den).trans
          (includeConstantList_preserves_den (pool.includeCoeff (NativeCoeff.make q ⟨1,0,0,0⟩)) qs)
      · exact ih (pool.includeCoeff (NativeCoeff.make a ⟨1,0,0,0⟩)) hq

private theorem includePivotConstants_den (pool : FloorPool) (s g gh debit q : ℚ)
    (hq : q∈pivotConstantArguments s g gh debit) :
    q.den ∣ (includePivotConstants pool s g gh debit).denominator :=
  includeConstantList_den pool (pivotConstantArguments s g gh debit) q hq

private theorem preparePivotConstants?_exists (D : ℕ) (s g gh debit : ℚ)
    (hd : ∀ q∈pivotConstantArguments s g gh debit, q.den ∣ D) :
    ∃ c, preparePivotConstants? D s g gh debit=some c := by
  have h0 := hd 1 (by simp [pivotConstantArguments])
  have h1 := hd (1/2) (by simp [pivotConstantArguments])
  have h2 := hd g (by simp [pivotConstantArguments])
  have h3 := hd ((1+g)/2) (by simp [pivotConstantArguments])
  have h4 := hd ((1+g+2*s)/2) (by simp [pivotConstantArguments])
  have h5 := hd s (by simp [pivotConstantArguments])
  have h6 := hd (g-gh) (by simp [pivotConstantArguments])
  have h7 := hd debit (by simp [pivotConstantArguments])
  simp only [preparePivotConstants?,scaledConstant?,h0,h1,h2,h3,h4,h5,h6,h7,ite_true,
    Option.bind_eq_bind',Option.bind_some]
  exact ⟨_,rfl⟩

private theorem lineValue_atRat (D : ℕ) (u v : ℤ) (x : ℚ) :
    lineValue D u v (x:ℝ)=(((u:ℚ)/(D:ℚ)+(v:ℚ)/(D:ℚ)*x:ℚ):ℝ) := by
  exact formValue_rat ((⟨u,v⟩ : FrozenForm).payload D) x

private def FloorPool.Carries (pool : FloorPool) (i : ℕ) (a : AffineOperand) : Prop :=
  ∃ f∈pool.fields, f.index=i ∧ f.operand.affine=a.affine

private theorem internFloor_carries (a : AffineOperand) (ha : a.Coherent)
    (pool : FloorPool) (hp : pool.Coherent) :
    (internFloor a pool).2.Carries (internFloor a pool).1 a :=
  internFloor_field a ha pool hp

private theorem FloorPool.Carries.intern (pool : FloorPool) (i : ℕ) (a b : AffineOperand)
    (h : pool.Carries i a) : (internFloor b pool).2.Carries i a := by
  obtain ⟨f,hf,hi,ha⟩ := h
  exact ⟨f,internFloor_preserves b pool f hf,hi,ha⟩

private theorem FloorPool.Carries.value (pool : FloorPool) (i : ℕ) (a : AffineOperand)
    (h : pool.Carries i a) (values : ℕ → ℤ) (env : List ℤ) (x : ℝ)
    (hr : pool.Ready values env x) : values i=⌊a.affine.cont env x⌋ := by
  obtain ⟨f,hf,hi,ha⟩ := h
  simpa only [hi,ha] using hr f hf

private def PivotFloorSlots.Valid (slots : PivotFloorSlots) (pool : FloorPool) (s g gh : ℚ) : Prop :=
  pool.Carries slots.principal (AffineOperand.make true 0 (1+g)) ∧
  pool.Carries slots.delta (AffineOperand.make true (1/2) s) ∧
  (match slots.sector with | none => True | some i => pool.Carries i (AffineOperand.make true (1/2) (g-gh))) ∧
  (match slots.tail with | none => True | some i => pool.Carries i (AffineOperand.make true 0 (2*s))) ∧
  (match slots.stop with | none => True | some i => pool.Carries i (AffineOperand.make true 0 (1+g+2*s)))

private theorem preparePivotFloorSlots_valid (s g gh : ℚ) (hasHalf hasFold hasAlternating : Bool)
    (pool : FloorPool) (hp : pool.Coherent) :
    let result := preparePivotFloorSlots s g gh hasHalf hasFold hasAlternating pool
    result.1.Valid result.2 s g gh := by
  unfold preparePivotFloorSlots
  cases hasHalf <;> cases hasFold <;> cases hasAlternating <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,PivotFloorSlots.Valid]
  all_goals
    repeat' first
      | exact True.intro
      | exact hp
      | exact AffineOperand.make_coherent _ _ _
      | apply internFloor_carries
      | apply FloorPool.Carries.intern
      | apply internFloor_coherent
      | apply And.intro

private theorem preparePivotFloorSlots_flags (s g gh : ℚ) (hasHalf hasFold hasAlternating : Bool)
    (pool : FloorPool) :
    let slots := (preparePivotFloorSlots s g gh hasHalf hasFold hasAlternating pool).1
    slots.sector.isSome=hasHalf ∧ slots.tail.isSome=hasFold ∧ slots.stop.isSome=hasAlternating := by
  cases hasHalf <;> cases hasFold <;> cases hasAlternating <;>
    simp only [preparePivotFloorSlots,Bool.false_eq_true,ite_false,ite_true,
      Option.isSome_none,Option.isSome_some,and_self]

private theorem AffineOperand.make_reciprocal_cont (a b : ℚ) (env : List ℤ) (x : ℝ) :
    (AffineOperand.make true a b).affine.cont env x=(a:ℝ)+(b:ℝ)*x⁻¹ := by
  by_cases hb : b=0
  · simp [AffineOperand.make,AffineOperand.affine,hb,Affine.cont,Coeff.eval,ICoeff.eval]
  · simp [AffineOperand.make,AffineOperand.affine,hb,Affine.cont,Coeff.eval,ICoeff.eval]

/- Integer specialization of strict arithmetic-boundary normalization. Matching
   the Nat payload forces arithmetic underneath an Int constructor as well.
   This is a finite constructor match, never a traversal of a numeral. -/
private def withInt {α : Type} (z : ℤ) (k : (v : ℤ) → v=z → α) : α :=
  match z with
  | .ofNat 0 => k (.ofNat 0) rfl
  | .ofNat (Nat.succ n) => k (.ofNat (Nat.succ n)) rfl
  | .negSucc 0 => k (.negSucc 0) rfl
  | .negSucc (Nat.succ n) => k (.negSucc (Nat.succ n)) rfl

private theorem withInt_eq {α : Type} (z : ℤ) (k : (v : ℤ) → v=z → α) : withInt z k=k z rfl := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

private def withFrozenForm {α : Type} (f : FrozenForm) (k : FrozenForm → α) : α :=
  withInt f.intercept fun u _ => withInt f.slope fun v _ => k ⟨u,v⟩

private theorem withFrozenForm_eq {α : Type} (f : FrozenForm) (k : FrozenForm → α) :
    withFrozenForm f k=k f := by
  simp only [withFrozenForm,withInt_eq]

private def withNativePoint {α : Type} (p : NativePoint) (k : NativePoint → α) : α :=
  withInt p.fraction.num fun n _ => withInt p.fraction.den fun d hd =>
    k ⟨⟨n,d⟩,by rw [hd]; exact p.positive⟩

private theorem withNativePoint_eq {α : Type} (p : NativePoint) (k : NativePoint → α) :
    withNativePoint p k=k p := by
  simp only [withNativePoint,withInt_eq]

private def withFieldChart {α : Type} : FieldChart → (FieldChart → α) → α
  | [], k => k []
  | r::rs, k =>
      withNativePoint r.lower fun lower => withNativePoint r.upper fun upper =>
        withFrozenForm r.value fun value => withFieldChart rs fun rest => k (⟨lower,upper,value⟩::rest)

private theorem withFieldChart_eq {α : Type} (chart : FieldChart) (k : FieldChart → α) :
    withFieldChart chart k=k chart := by
  induction chart generalizing k with
  | nil => rfl
  | cons r rs ih => simp only [withFieldChart,withNativePoint_eq,withFrozenForm_eq,ih]

private def withPivotConstants {α : Type} (c : PivotConstants) (k : PivotConstants → α) : α :=
  withInt c.unit fun unit _ => withInt c.halfUnit fun halfUnit _ =>
    withInt c.move fun move _ => withInt c.principalHalf fun principalHalf _ =>
      withInt c.foldHalf fun foldHalf _ => withInt c.suffix fun suffix _ =>
        withInt c.halfGap fun halfGap _ => withInt c.debit fun debit _ =>
          k ⟨unit,halfUnit,move,principalHalf,foldHalf,suffix,halfGap,debit⟩

private theorem withPivotConstants_eq {α : Type} (c : PivotConstants) (k : PivotConstants → α) :
    withPivotConstants c k=k c := by
  simp only [withPivotConstants,withInt_eq]

private def withPivotBand {α : Type} (b : PivotBand) (k : PivotBand → α) : α :=
  withInt b.principal fun principal _ => withInt b.total fun total _ =>
    withInt b.delta fun delta _ => withInt b.sector fun sector _ =>
      k ⟨principal,total,delta,sector,b.degreeOne,b.hasHalf⟩

private theorem withPivotBand_eq {α : Type} (b : PivotBand) (k : PivotBand → α) : withPivotBand b k=k b := by
  simp only [withPivotBand,withInt_eq]

private def TypedPivotHeader.materialize (header : TypedPivotHeader) : TypedPivotHeader :=
  withPivotConstants header.constants fun constants => {header with constants := constants}

private theorem TypedPivotHeader.materialize_eq (header : TypedPivotHeader) : header.materialize=header := by
  simp only [TypedPivotHeader.materialize,withPivotConstants_eq]

private def TypedPivotHeader.withMaterialized {α : Type} (header : TypedPivotHeader)
    (k : TypedPivotHeader → α) : α :=
  withPivotConstants header.constants fun constants => k {header with constants := constants}

private theorem TypedPivotHeader.withMaterialized_eq {α : Type} (header : TypedPivotHeader)
    (k : TypedPivotHeader → α) : header.withMaterialized k=k header := by
  simp only [TypedPivotHeader.withMaterialized,withPivotConstants_eq]

private def withShapeFieldsChecked {α : Type} (c : PivotConstants) (band : PivotBand) (lo hi : NativePoint)
    (k : ShapeFields → α) : α :=
  let zero := fieldLine lo hi 0 0
  let x := fieldLine lo hi 0 c.unit
  let move := fieldLine lo hi c.move 0
  let principal := fieldLine lo hi (2*c.principalHalf) 0
  let finish := fieldLine lo hi (2*c.foldHalf) 0
  withFieldChart (fieldLine lo hi (-c.principalHalf)
    (if band.degreeOne then c.unit else band.principal*c.halfUnit)) fun halfLeft =>
  withFieldChart (fieldLine lo hi c.foldHalf
    (if band.degreeOne then -c.unit else -band.total*c.halfUnit)) fun halfRight =>
  withFieldChart (fieldAdd move (fieldAdd
    (if band.degreeOne then fieldAbs halfLeft else halfLeft) (fieldAbs halfRight))) fun mass =>
  withFieldChart (fieldAbs (fieldLine lo hi c.suffix (-band.delta*c.unit))) fun delta =>
  withFieldChart (if band.degreeOne then
    fieldWidth lo hi (fieldMax zero (fieldLine lo hi (2*c.foldHalf) (-c.unit))) x else zero) fun exception =>
  withFieldChart (if band.degreeOne then
    fieldWidth lo hi (fieldMax zero (fieldMax move (fieldLine lo hi (2*c.foldHalf) (-c.unit))))
      (fieldMin x finish) else zero) fun exceptionPrime =>
  withFieldChart (if band.degreeOne then
    fieldWidth lo hi
      (fieldMax move (fieldMax zero (fieldMax
        (fieldLine lo hi (2*c.principalHalf) (-c.unit))
        (fieldLine lo hi (2*c.foldHalf) (-c.unit)))))
      (fieldMin x (fieldMin principal finish)) else zero) fun shared =>
  k ⟨mass,delta,exception,exceptionPrime,shared⟩

private theorem withShapeFieldsChecked_eq {α : Type} (c : PivotConstants) (band : PivotBand)
    (lo hi : NativePoint) (k : ShapeFields → α) :
    withShapeFieldsChecked c band lo hi k=k (shapeFields c band lo hi) := by
  simp only [withShapeFieldsChecked,withFieldChart_eq,shapeFields]

private def withTagFieldsChecked {α : Type} (c : PivotConstants) (band : PivotBand) (j : ℤ)
    (lo hi : NativePoint) (k : TagFields → α) : α :=
  let zero := fieldLine lo hi 0 0
  let x := fieldLine lo hi 0 c.unit
  let move := fieldLine lo hi c.move 0
  withInt j fun j _ =>
  withInt (2*c.principalHalf) fun principal _ => withInt (2*c.foldHalf) fun finish _ =>
  let C := if band.degreeOne then j else if j<band.principal then band.principal-1 else band.principal
  let T := if band.degreeOne then j+1 else if j<band.principal then band.total
    else if j<band.total then band.total-1 else band.total+1
  withFieldChart (fieldMax move (fieldMax zero (fieldMax
    (fieldLine lo hi principal (-C*c.unit)) (fieldLine lo hi finish (-T*c.unit))))) fun lower =>
  withFieldChart (fieldMin x (fieldMin
    (fieldLine lo hi principal ((1-C)*c.unit)) (fieldLine lo hi finish ((1-T)*c.unit)))) fun upper =>
  withFieldChart (fieldWidth lo hi lower upper) fun width =>
  let presenceUpper := if j<band.principal then principal else finish
  withFieldChart (fieldWidth lo hi (fieldMax move (fieldLine lo hi 0 (j*c.unit)))
    (fieldMin (fieldLine lo hi presenceUpper 0) (fieldLine lo hi 0 ((j+1)*c.unit)))) fun occupied =>
  withFieldChart (if j<band.principal then fieldSub x occupied
    else if j<band.total then fieldSub x occupied else occupied) fun presence =>
  withFieldChart (fieldSub presence width) fun complement =>
  if band.hasHalf then
    withFieldChart (fieldLine lo hi c.halfGap (c.halfUnit-band.sector*c.unit)) fun seam =>
    withFieldChart (fieldWidth lo hi lower (fieldMin upper seam)) fun lowerHalf =>
    withFieldChart (fieldWidth lo hi (fieldMax lower seam) upper) fun upperHalf =>
    k ⟨j,lower,upper,width,complement,lowerHalf,upperHalf⟩
  else k ⟨j,lower,upper,width,complement,width,zero⟩

private theorem withTagFieldsChecked_eq {α : Type} (c : PivotConstants) (band : PivotBand) (j : ℤ)
    (lo hi : NativePoint) (k : TagFields → α) :
    withTagFieldsChecked c band j lo hi k=k (tagFields c band j lo hi) := by
  cases hh : band.hasHalf <;>
    simp only [withTagFieldsChecked,withInt_eq,withFieldChart_eq,tagFields,hh,
      Bool.false_eq_true,ite_false,ite_true]

private def withGainFieldsChecked {α : Type} (band : PivotBand) (shape : ShapeFields) (tag : TagFields)
    (lo hi : NativePoint) (k : GainFields → α) : α :=
  let exceptional := band.degreeOne && tag.period==1
  let f := if exceptional then shape.exception else fieldLine lo hi 0 0
  let f' := if exceptional then shape.exceptionPrime else fieldLine lo hi 0 0
  withFieldChart (fieldAdd (fieldSub (fieldAdd (fieldScale 2 tag.width) tag.complement) shape.mass) f) fun common =>
  withFieldChart (fieldAdd tag.width f') fun solo =>
  k ⟨tag.period,solo,common,tag.lowerHalf,tag.upperHalf,band.hasHalf⟩

private theorem withGainFieldsChecked_eq {α : Type} (band : PivotBand) (shape : ShapeFields) (tag : TagFields)
    (lo hi : NativePoint) (k : GainFields → α) :
    withGainFieldsChecked band shape tag lo hi k=k (prepareGainFields band shape tag lo hi) := by
  simp only [withGainFieldsChecked,withFieldChart_eq,prepareGainFields]

private def withKeyedPivotFields {α : Type} (c : PivotConstants) (band : PivotBand)
    (lo hi : NativePoint) (shape : ShapeFields) :
    List ℤ → ((List TagFields × List GainFields) → α) → α
  | [], k => k ([],[])
  | j::js, k =>
      withTagFieldsChecked c band j lo hi fun tag =>
        withGainFieldsChecked band shape tag lo hi fun gain =>
          withKeyedPivotFields c band lo hi shape js fun rest => k (tag::rest.1,gain::rest.2)

private theorem withKeyedPivotFields_eq {α : Type} (c : PivotConstants) (band : PivotBand)
    (lo hi : NativePoint) (shape : ShapeFields) (keys : List ℤ)
    (k : (List TagFields × List GainFields) → α) :
    withKeyedPivotFields c band lo hi shape keys k=
      k (keys.map (fun j => tagFields c band j lo hi),
        keys.map (fun j => prepareGainFields band shape (tagFields c band j lo hi) lo hi)) := by
  induction keys generalizing k with
  | nil => rfl
  | cons j js ih =>
      simp only [withKeyedPivotFields,withTagFieldsChecked_eq,withGainFieldsChecked_eq,ih,List.map_cons]

private def TypedPivotHeader.withPrepared {α : Type} (header : TypedPivotHeader) (env : List ℤ)
    (values : ℕ → ℤ) (lo hi : NativePoint) (k : CachedTypedPivotFields → α) : α :=
  withNativePoint lo fun lo => withNativePoint hi fun hi =>
    withPivotBand (header.band env values) fun band =>
      withShapeFieldsChecked header.constants band lo hi fun shape =>
        withKeyedPivotFields header.constants band lo hi shape (uniquePeriodKeys (periodKeys band)) fun fields =>
          k ⟨band,⟨shape,fields.1,fields.2⟩⟩

private theorem TypedPivotHeader.withPrepared_eq {α : Type} (header : TypedPivotHeader) (env : List ℤ)
    (values : ℕ → ℤ) (lo hi : NativePoint) (k : CachedTypedPivotFields → α) :
    header.withPrepared env values lo hi k=k (header.prepareCached env values lo hi) := by
  simp only [TypedPivotHeader.withPrepared,withNativePoint_eq,withPivotBand_eq,
    withShapeFieldsChecked_eq,withKeyedPivotFields_eq,TypedPivotHeader.prepareCached,
    pivotFields,cachePivotFields,List.map_map,Function.comp_def]

private def TypedPivotHeader.runChecked (header : TypedPivotHeader) (env : List ℤ)
    (values : ℕ → ℤ) (lo hi : NativePoint) : FieldChart :=
  withNativePoint lo fun lo => withNativePoint hi fun hi =>
    header.withPrepared env values lo hi (header.consumeCached lo hi)

private theorem TypedPivotHeader.runChecked_eq (header : TypedPivotHeader) (env : List ℤ)
    (values : ℕ → ℤ) (lo hi : NativePoint) :
    header.runChecked env values lo hi=header.consumeCached lo hi (header.prepareCached env values lo hi) :=
  by simp only [TypedPivotHeader.runChecked,withNativePoint_eq,TypedPivotHeader.withPrepared_eq]

end GExpr.PivotDispatch
end CatalanCore.Uniform.Content.Generic.UR
