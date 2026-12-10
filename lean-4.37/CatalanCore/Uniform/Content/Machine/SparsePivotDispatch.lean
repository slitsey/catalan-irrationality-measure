module
import all CatalanCore.Uniform.Content.Machine.SparsePivotNative
import all CatalanCore.Uniform.Content.Machine.SparseCompilerCore
import all CatalanCore.Uniform.Content.Machine.SparseCompilerCoreCorrectness
import all CatalanCore.Uniform.Content.Machine.SparseChartCorrectness
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity MeasureTheory Set Filter
namespace GExpr.PivotDispatch

private def outerGuardJoin : Option Guard → Option Guard → Option Guard
  | none,b => b
  | a,none => a
  | some a,some b => some (.and a b)

private noncomputable def outerGuardValue (g : Option Guard) (env : List ℤ) (x : ℝ) : Prop :=
  match g with | none => True | some g => g.cont env x

private theorem outerGuardJoin_value (a b : Option Guard) (env : List ℤ) (x : ℝ) :
    outerGuardValue (outerGuardJoin a b) env x ↔
      outerGuardValue a env x ∧ outerGuardValue b env x := by
  cases a <;> cases b <;> simp [outerGuardJoin,outerGuardValue,Guard.cont]

/- A single AND-spine visit separates physical controls from the remaining
integer/parity program. No integer-floor traversal occurs in this split. -/
private def outerSplitGuard : Guard → Option Guard × Option Guard
  | .and a b =>
      let p := outerSplitGuard a
      let q := outerSplitGuard b
      (outerGuardJoin p.1 q.1,outerGuardJoin p.2 q.2)
  | .affine a strict =>
      match a.coord with
      | .physical => (some (.affine a strict),none)
      | .reciprocal => (none,some (.affine a strict))
  | g => (none,some g)

private theorem outerSplitGuard_value (g : Guard) (env : List ℤ) (x : ℝ) :
    g.cont env x ↔ outerGuardValue (outerSplitGuard g).1 env x ∧
      outerGuardValue (outerSplitGuard g).2 env x := by
  induction g with
  | affine a strict =>
      cases hc : a.coord <;> simp [outerSplitGuard,hc,outerGuardValue]
  | integer a b strict => simp [outerSplitGuard,outerGuardValue]
  | and a b ha hb =>
      simp only [outerSplitGuard,outerGuardJoin_value,Guard.cont]
      rw [ha,hb]
      tauto
  | or a b ha hb => simp [outerSplitGuard,outerGuardValue]
  | not a ha => simp [outerSplitGuard,outerGuardValue]

private def outerGuardRuns (env : List ℤ) (lo hi : ℚ) : Option Guard →
    List (HeadCompile.Run Bool)
  | none => HeadCompile.single lo hi true
  | some g => HeadCompile.Kernel.guardRuns env lo hi g

private theorem outerGuardRuns_partition (env : List ℤ) (lo hi : ℚ) (hlo : 0<lo)
    (g : Option Guard) :
    HeadCompile.Run.Partition lo hi (outerGuardRuns env lo hi g) := by
  cases g with
  | none => exact HeadCompile.single_partition lo hi true
  | some g => exact GExpr.ChartCompile.guard_partition env lo hi g hlo

/- One physical control mask per live domain, independent of the floor cache. -/
private def outerMaskBands (env : List ℤ) (lo hi : ℚ) :
    List (Option Guard) → List (HeadCompile.Run (List Bool))
  | [] => HeadCompile.single lo hi []
  | g::gs => HeadCompile.Run.overlay List.cons
      (outerGuardRuns env lo hi g) (outerMaskBands env lo hi gs)

private theorem outerMaskBands_partition (env : List ℤ) (lo hi : ℚ) (hlo : 0<lo)
    (gs : List (Option Guard)) :
    HeadCompile.Run.Partition lo hi (outerMaskBands env lo hi gs) := by
  induction gs with
  | nil => exact HeadCompile.single_partition lo hi []
  | cons g gs ih =>
      exact HeadCompile.Run.partition_overlay List.cons lo hi _ _
        (outerGuardRuns_partition env lo hi hlo g) ih

/- Peeling the maximum spine never inspects or copies the opaque scalar base. -/
/- T1 I has one binder/add; F has two binders/scale. -/
private def outerIsPivotLeaf : GExpr → Bool
  | .choose _ (.sum _ _ (.sum _ _ (.min _ (.add _ _)))) (.affine _ _ _) => true
  | _ => false

private def outerPeelMaxAcc (E : GExpr) (acc : List GExpr) : GExpr × List GExpr :=
  match E with
  | .max a b => if outerIsPivotLeaf b then outerPeelMaxAcc a (b::acc) else (E,acc)
  | _ => (E,acc)
termination_by structural E -- kernel-ok: structural recursion on the maximum spine

private theorem outerPeelMaxAcc_rebuild (E : GExpr) (acc : List GExpr) :
    (outerPeelMaxAcc E acc).2.foldl GExpr.max (outerPeelMaxAcc E acc).1 =
      acc.foldl GExpr.max E := by
  induction E generalizing acc with
  | max a b ha hb =>
      rw [outerPeelMaxAcc]
      split
      · exact ha (b::acc)
      · rfl
  | affine a b off => rfl
  | integer a => rfl
  | add a b ha hb => rfl
  | scale c a ha => rfl
  | indexScale c a ha => rfl
  | min a b ha hb => rfl
  | choose g a b ha hb => rfl
  | sum l u body ih => rfl
  | labels order body ih => rfl
  | residue a => rfl

private theorem outerGuardRuns_value (env : List ℤ) (lo hi : ℚ) (hlo : 0<lo)
    (g : Option Guard) (r : HeadCompile.Run Bool)
    (hr : r∈outerGuardRuns env lo hi g) (x : ℝ) (hx : r.Active x) :
    r.value=true ↔ outerGuardValue g env x := by
  cases g with
  | none =>
      have hv := HeadCompile.single_value lo hi true r hr
      simp only [hv,outerGuardValue]
  | some g =>
      exact HeadCompile.guardRuns_sound env lo hi g hlo r
        (by simpa only [outerGuardRuns,HeadCompile.Kernel.guardRuns_eq] using hr) x hx

private theorem outerMaskBands_value (env : List ℤ) (lo hi : ℚ) (hlo : 0<lo)
    (gs : List (Option Guard)) (r : HeadCompile.Run (List Bool))
    (hr : r∈outerMaskBands env lo hi gs) (x : ℝ) (hx : r.Active x) :
    List.Forall₂ (fun b g => b=true ↔ outerGuardValue g env x) r.value gs := by
  induction gs generalizing r with
  | nil =>
      have hv := HeadCompile.single_value lo hi ([] : List Bool) r hr
      rw [hv]
      exact List.Forall₂.nil
  | cons g gs ih =>
      obtain ⟨a,ha,b,hb,hov⟩ := HeadCompile.Run.overlay_sound List.cons _ _ r hr
      have hv := HeadCompile.Run.overlap_active List.cons a b r hov x hx
      rw [hv.2.2]
      exact List.Forall₂.cons
        (outerGuardRuns_value env lo hi hlo g a ha x hv.1)
        (ih b hb hv.2.1)

/- A native band compiler proves the same expression on each positive band.
This generic refinement consumes its certificate without rechecking any body. -/
private theorem outerRefine_correct {α : Type} (E : GExpr) (env : List ℤ)
    (lo hi : ℚ) (bands : List (HeadCompile.Run α))
    (parts : HeadCompile.Run α → List (HeadCompile.Run Form))
    (hBands : HeadCompile.Run.Partition lo hi bands)
    (hParts : ∀ p∈bands, GExpr.ChartCompile.Correct E env p.lower p.upper (parts p)) :
    GExpr.ChartCompile.Correct E env lo hi (bands.flatMap parts) := by
  refine ⟨HeadCompile.Run.partition_refine lo hi bands parts hBands
    (fun p hp => (hParts p hp).1),?_⟩
  have hall := HeadCompile.Run.eventually_all_mem bands
    (fun p x => ∀ r∈parts p, r.Active x → formValue r.value x=E.contAt env x)
    (fun p hp => (hParts p hp).2)
  filter_upwards [hall] with x hx r hr hact
  obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hr
  exact hx p hp r hr hact

#print axioms outerSplitGuard_value
#print axioms outerMaskBands_partition
#print axioms outerPeelMaxAcc_rebuild
#print axioms outerMaskBands_value
#print axioms outerRefine_correct
private structure HeaderGuard where
  physical : List Guard
  dynamic : GuardProgram

private def splitHeaderGuard? : Guard → FloorPool → Option (HeaderGuard × FloorPool)
  | .affine a strict, pool => some (⟨[.affine a strict],.constant true⟩,pool)
  | .integer a b strict, pool => do
      let (p,pool') ← lowerInteger? a pool
      let (q,pool'') ← lowerInteger? b pool'
      pure (⟨[],.integer p q strict⟩,pool'')
  | .and a b, pool => do
      let (p,pool') ← splitHeaderGuard? a pool
      let (q,pool'') ← splitHeaderGuard? b pool'
      pure (⟨p.physical++q.physical,.and p.dynamic q.dynamic⟩,pool'')
  | .or _ _, _ => none
  | .not _, _ => none

private theorem splitHeaderGuard?_correct (g : Guard) (pool : FloorPool)
    (p : HeaderGuard) (out : FloorPool) (h : splitHeaderGuard? g pool=some (p,out))
    (hp : pool.Coherent) : out.Coherent ∧ pool.Extends out ∧
      ∀ (values : ℕ → ℤ) (env : List ℤ) (x : ℝ), out.Ready values env x →
        (g.cont env x ↔ (∀ a∈p.physical, a.cont env x) ∧ p.dynamic.cont env values x) := by
  induction g generalizing pool p out with
  | affine a strict =>
      have he : ((⟨[Guard.affine a strict],.constant true⟩ : HeaderGuard),pool)=(p,out) := by
        simpa [splitHeaderGuard?] using h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      refine ⟨hp,fun _ h => h,?_⟩
      intro values env x _
      simp [GuardProgram.cont]
  | integer a b strict =>
      cases hpa : lowerInteger? a pool with
      | none => simp [splitHeaderGuard?,hpa] at h
      | some pa =>
          rcases pa with ⟨pa,mid⟩
          cases hpb : lowerInteger? b mid with
          | none => simp [splitHeaderGuard?,hpa,hpb] at h
          | some pb =>
              rcases pb with ⟨pb,last⟩
              have he : ((⟨[],.integer pa pb strict⟩ : HeaderGuard),last)=(p,out) := by
                simpa [splitHeaderGuard?,hpa,hpb] using h
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
              obtain ⟨hm,hea,hva⟩ := lowerInteger?_correct a pool pa mid hpa hp
              obtain ⟨hl,heb,hvb⟩ := lowerInteger?_correct b mid pb last hpb hm
              refine ⟨hl,fun f hf => heb f (hea f hf),?_⟩
              intro values env x hv
              simp [Guard.cont,GuardProgram.cont,hva values env x
                (mid.ready_of_extends last heb values env x hv),hvb values env x hv]
  | and a b ha hb =>
      cases hpa : splitHeaderGuard? a pool with
      | none => simp [splitHeaderGuard?,hpa] at h
      | some pa =>
          rcases pa with ⟨pa,mid⟩
          cases hpb : splitHeaderGuard? b mid with
          | none => simp [splitHeaderGuard?,hpa,hpb] at h
          | some pb =>
              rcases pb with ⟨pb,last⟩
              have he : ((⟨pa.physical++pb.physical,.and pa.dynamic pb.dynamic⟩ : HeaderGuard),last)=(p,out) := by
                simpa [splitHeaderGuard?,hpa,hpb] using h
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
              obtain ⟨hm,hea,hva⟩ := ha pool pa mid hpa hp
              obtain ⟨hl,heb,hvb⟩ := hb mid pb last hpb hm
              refine ⟨hl,fun f hf => heb f (hea f hf),?_⟩
              intro values env x hv
              have hla := hva values env x (mid.ready_of_extends last heb values env x hv)
              have hlb := hvb values env x hv
              simp only [Guard.cont,GuardProgram.cont,hla,hlb]
              constructor
              · intro h
                refine ⟨?_,h.1.2,h.2.2⟩
                intro a ha
                rcases List.mem_append.mp ha with ha | ha
                · exact h.1.1 a ha
                · exact h.2.1 a ha
              · intro h
                exact ⟨⟨fun a ha => h.1 a (List.mem_append_left _ ha),h.2.1⟩,
                  ⟨fun a ha => h.1 a (List.mem_append_right _ ha),h.2.2⟩⟩
  | or a b ha hb => simp [splitHeaderGuard?] at h
  | not a ha => simp [splitHeaderGuard?] at h


private structure OuterLeaf where
  physical : List Guard
  dynamic : GuardProgram
  body : ScoreProgram
  filler : NativeForm

/- A single validated leaf walk emits both physical controls and native fields.
The same pool is threaded to the next leaf; no copied expected AST comparison. -/
private def outerReadLeaf? (E : GExpr) (pool : FloorPool) :
    Option (OuterLeaf × FloorPool) :=
  match E with
  | .choose g A (.affine a b _) => do
      let (guard,pool') ← splitHeaderGuard? g pool
      let (body,pool'') ← lowerScore? 1 A pool'
      let filler ← readForm? a b
      pure (⟨guard.physical,guard.dynamic,body,filler⟩,pool''.includeForm filler)
  | _ => none

private noncomputable def OuterLeaf.cont (leaf : OuterLeaf) (env : List ℤ)
    (values : ℕ → ℤ) (x : ℝ) : ℝ := by
  classical
  exact if leaf.dynamic.cont env values x then leaf.body.cont env values x
    else formValue (leaf.filler.payload env) x

private noncomputable def OuterLeaf.maskedCont (leaf : OuterLeaf) (env : List ℤ)
    (values : ℕ → ℤ) (x : ℝ) : ℝ := by
  classical
  exact if (∀ g∈leaf.physical,g.cont env x) then leaf.cont env values x
    else formValue (leaf.filler.payload env) x

private theorem outerReadLeaf?_correct (E : GExpr) (pool : FloorPool)
    (leaf : OuterLeaf) (out : FloorPool) (h : outerReadLeaf? E pool=some (leaf,out))
    (hp : pool.Coherent) : out.Coherent ∧ pool.Extends out ∧
      ∀ (values : ℕ → ℤ) (env : List ℤ) (x : ℝ), out.Ready values env x → x≠0 →
        E.contAt env x = leaf.maskedCont env values x := by
  classical
  cases E with
  | choose g A B =>
      cases B with
      | affine a b off =>
          cases hg : splitHeaderGuard? g pool with
          | none => simp [outerReadLeaf?,hg] at h
          | some guardMid =>
              rcases guardMid with ⟨guard,mid⟩
              cases hb : lowerScore? 1 A mid with
              | none => simp [outerReadLeaf?,hg,hb] at h
              | some bodyLast =>
                  rcases bodyLast with ⟨body,last⟩
                  cases hf : readForm? a b with
                  | none => simp [outerReadLeaf?,hg,hb,hf] at h
                  | some filler =>
                      have he : ((⟨guard.physical,guard.dynamic,body,filler⟩ : OuterLeaf),
                          last.includeForm filler)=(leaf,out) := by
                        simpa [outerReadLeaf?,hg,hb,hf] using h
                      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
                      obtain ⟨hm,hem,hgm⟩ := splitHeaderGuard?_correct g pool guard mid hg hp
                      obtain ⟨hl,hel,hbl⟩ := lowerScore?_correct A 1 mid body last hb hm
                      refine ⟨hl,fun f hf => hel f (hem f hf),?_⟩
                      intro values env x hv hx
                      have hvl : last.Ready values env x := hv
                      have hvm := mid.ready_of_extends last hel values env x hvl
                      have hguard := hgm values env x hvm
                      have hbody : body.cont env values x=A.contAt env x := by
                        simpa only [Rat.cast_one,one_mul] using hbl values env x hvl hx
                      have hfill : formValue (filler.payload env) x =
                          (a.eval env : ℝ)+(b.eval env : ℝ)*x := by
                        rw [readForm?_sound a b filler hf env]
                        rfl
                      change (if g.cont env x then A.contAt env x else
                        (a.eval env : ℝ)+(b.eval env : ℝ)*x) = _
                      dsimp only [OuterLeaf.maskedCont,OuterLeaf.cont]
                      rw [hbody,hfill,hguard]
                      split_ifs <;> first | rfl | tauto
      | _ => simp [outerReadLeaf?] at h
  | _ => simp [outerReadLeaf?] at h

/- These values occur only in proofs. They certify off-domain filler equality
without computing any inactive floor stream in the dispatcher runtime. -/
private noncomputable def outerActualFloors (pool : FloorPool) (env : List ℤ)
    (x : ℝ) (i : ℕ) : ℤ :=
  match pool.fields[i]? with
  | none => 0
  | some f => ⌊f.operand.affine.cont env x⌋

private theorem outerActualFloors_ready (pool : FloorPool) (env : List ℤ) (x : ℝ) :
    pool.Ready (outerActualFloors pool env x) env x := by
  intro f hf
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hf
  have hil : i<pool.next := by
    obtain ⟨hil,_⟩ := List.getElem?_eq_some_iff.mp hi
    have hlen := congrArg List.length pool.indexed
    simp only [List.length_map,List.length_range] at hlen
    omega
  have hindex := congrArg (fun fs : List ℕ => fs[i]?) pool.indexed
  simp only [List.getElem?_map,hi,Option.map_some,List.getElem?_range hil] at hindex
  have heq : f.index=i := Option.some.inj hindex
  simp only [outerActualFloors,heq,hi]

private theorem outerReadLeaf?_inactive (E : GExpr) (pool : FloorPool)
    (leaf : OuterLeaf) (out : FloorPool) (h : outerReadLeaf? E pool=some (leaf,out))
    (hp : pool.Coherent) (env : List ℤ) (x : ℝ) (hx : x≠0)
    (hOff : ¬∀ g∈leaf.physical,g.cont env x) :
    E.contAt env x=formValue (leaf.filler.payload env) x := by
  have he := (outerReadLeaf?_correct E pool leaf out h hp).2.2
    (outerActualFloors out env x) env x (outerActualFloors_ready out env x) hx
  simpa only [OuterLeaf.maskedCont,ite_eq_right hOff] using he

private def outerReadLeaves? : List GExpr → FloorPool →
    Option (List OuterLeaf × FloorPool)
  | [],pool => some ([],pool)
  | E::Es,pool => do
      let (leaf,pool') ← outerReadLeaf? E pool
      let (leaves,pool'') ← outerReadLeaves? Es pool'
      pure (leaf::leaves,pool'')

private theorem outerReadLeaves?_correct (Es : List GExpr) (pool : FloorPool)
    (leaves : List OuterLeaf) (out : FloorPool)
    (h : outerReadLeaves? Es pool=some (leaves,out)) (hp : pool.Coherent) :
    out.Coherent ∧ pool.Extends out ∧
      List.Forall₂ (fun E leaf => ∀ (values : ℕ → ℤ) (env : List ℤ) (x : ℝ),
        out.Ready values env x → x≠0 → E.contAt env x=leaf.maskedCont env values x) Es leaves := by
  induction Es generalizing pool leaves out with
  | nil =>
      have he : (([],pool) : List OuterLeaf × FloorPool)=(leaves,out) := by
        simpa [outerReadLeaves?] using h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨hp,fun _ h => h,List.Forall₂.nil⟩
  | cons E Es ih =>
      cases hh : outerReadLeaf? E pool with
      | none => simp [outerReadLeaves?,hh] at h
      | some leafMid =>
          rcases leafMid with ⟨leaf,mid⟩
          cases ht : outerReadLeaves? Es mid with
          | none => simp [outerReadLeaves?,hh,ht] at h
          | some leavesLast =>
              rcases leavesLast with ⟨tail,last⟩
              have he : (leaf::tail,last)=(leaves,out) := by
                simpa [outerReadLeaves?,hh,ht] using h
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
              obtain ⟨hm,hem,hhead⟩ := outerReadLeaf?_correct E pool leaf mid hh hp
              obtain ⟨hl,hel,htail⟩ := ih mid tail last ht hm
              refine ⟨hl,fun f hf => hel f (hem f hf),List.Forall₂.cons ?_ htail⟩
              intro values env x hv hx
              exact hhead values env x (mid.ready_of_extends last hel values env x hv) hx

private def outerPhysicalGuard : List Guard → Option Guard
  | [] => none
  | g::gs => outerGuardJoin (some g) (outerPhysicalGuard gs)

private theorem outerPhysicalGuard_value (gs : List Guard) (env : List ℤ) (x : ℝ) :
    outerGuardValue (outerPhysicalGuard gs) env x ↔ ∀ g∈gs,g.cont env x := by
  induction gs with
  | nil => simp [outerPhysicalGuard,outerGuardValue]
  | cons g gs ih =>
      change outerGuardValue (outerGuardJoin (some g) (outerPhysicalGuard gs)) env x ↔ _
      rw [outerGuardJoin_value]
      change (g.cont env x ∧ outerGuardValue (outerPhysicalGuard gs) env x) ↔ _
      rw [ih]
      simp only [List.mem_cons]
      constructor
      · intro h a ha
        rcases ha with rfl | ha
        · exact h.1
        · exact h.2 a ha
      · intro h
        exact ⟨h g (by simp),fun a ha => h a (by simp [ha])⟩

private structure OuterFrozenLeaf where
  physical : Option Guard
  active : BandScore
  filler : IntegerForm

private def outerFinalizeLeaf? (D : ℕ) (leaf : OuterLeaf) : Option OuterFrozenLeaf := do
  let dynamic ← finalizeGuard? leaf.dynamic
  let body ← finalizeScore? D leaf.body
  let filler ← finalizeForm? D leaf.filler
  pure ⟨outerPhysicalGuard leaf.physical,.choose dynamic body (.affine filler),filler⟩

private def outerScalarForm (f : Form) : NativeForm :=
  ⟨NativeCoeff.make f.u ⟨1,0,0,0⟩,
    NativeCoeff.make f.v ⟨1,0,0,0⟩⟩

private theorem outerScalarForm_payload (f : Form) (env : List ℤ) :
    (outerScalarForm f).payload env=f := by
  cases f
  simp [outerScalarForm,NativeForm.payload,NativeCoeff.make_value,IndexForm.eval]

/- Scalar charts are read once for denominator accumulation, then frozen once.
No scalar callback occurs in the physical-mask or gain loops. -/
private def outerIncludeScalar (rs : List (HeadCompile.Run Form)) (pool : FloorPool) : FloorPool :=
  rs.foldl (fun p r => p.includeForm (outerScalarForm r.value)) pool

private theorem outerIncludeScalar_fields (rs : List (HeadCompile.Run Form)) (pool : FloorPool) :
    (outerIncludeScalar rs pool).fields=pool.fields := by
  induction rs generalizing pool with
  | nil => rfl
  | cons r rs ih =>
      exact ih (pool.includeForm (outerScalarForm r.value))

private def outerFreezeScalar? (D : ℕ) (env : List ℤ) :
    List (HeadCompile.Run Form) → Option (List (NativeRun FrozenForm))
  | [] => some []
  | r::rs => do
      let f ← finalizeForm? D (outerScalarForm r.value)
      let tail ← outerFreezeScalar? D env rs
      pure (⟨NativePoint.ofRat r.lower,NativePoint.ofRat r.upper,f.freeze env⟩::tail)

private theorem outerFreezeScalar?_emit (D : ℕ) (hD : 0<D) (env : List ℤ)
    (rs : List (HeadCompile.Run Form)) (out : List (NativeRun FrozenForm))
    (h : outerFreezeScalar? D env rs=some out) :
    out.map (FrozenForm.emit D)=rs := by
  induction rs generalizing out with
  | nil =>
      have he : ([] : List (NativeRun FrozenForm))=out := by
        simpa [outerFreezeScalar?] using h
      subst out
      rfl
  | cons r rs ih =>
      cases hf : finalizeForm? D (outerScalarForm r.value) with
      | none => simp [outerFreezeScalar?,hf] at h
      | some f =>
          cases ht : outerFreezeScalar? D env rs with
          | none => simp [outerFreezeScalar?,hf,ht] at h
          | some tail =>
              have he : (⟨NativePoint.ofRat r.lower,NativePoint.ofRat r.upper,
                  f.freeze env⟩::tail : List (NativeRun FrozenForm))=out := by
                simpa [outerFreezeScalar?,hf,ht] using h
              subst out
              have hform : (f.freeze env).payload D=r.value := by
                simpa only [IntegerForm.freeze,FrozenForm.payload,IntegerForm.payload,
                  outerScalarForm_payload] using
                    finalizeForm?_sound D hD (outerScalarForm r.value) f hf env
              have hhead : FrozenForm.emit D
                  ⟨NativePoint.ofRat r.lower,NativePoint.ofRat r.upper,f.freeze env⟩=r := by
                cases r
                simp only [FrozenForm.emit,NativeRun.emit,HeadCompile.Run.map,
                  NativePoint.ofRat_value,hform]
              simp only [List.map_cons,hhead,ih tail ht]

private theorem outerFinalizeLeaf?_correct (D : ℕ) (hD : 0<D)
    (leaf : OuterLeaf) (code : OuterFrozenLeaf) (h : outerFinalizeLeaf? D leaf=some code) :
    code.physical=outerPhysicalGuard leaf.physical ∧
      (∀ (env : List ℤ) (values : ℕ → ℤ) (x : ℝ),
        code.active.cont D env values x=leaf.cont env values x) ∧
      ∀ env : List ℤ, code.filler.payload D env=leaf.filler.payload env := by
  cases hg : finalizeGuard? leaf.dynamic with
  | none => simp [outerFinalizeLeaf?,hg] at h
  | some dynamic =>
      cases hb : finalizeScore? D leaf.body with
      | none => simp [outerFinalizeLeaf?,hg,hb] at h
      | some body =>
          cases hf : finalizeForm? D leaf.filler with
          | none => simp [outerFinalizeLeaf?,hg,hb,hf] at h
          | some filler =>
              have he : (⟨outerPhysicalGuard leaf.physical,
                  .choose dynamic body (.affine filler),filler⟩ : OuterFrozenLeaf)=code := by
                simpa [outerFinalizeLeaf?,hg,hb,hf] using h
              subst code
              refine ⟨rfl,?_,fun env => finalizeForm?_sound D hD leaf.filler filler hf env⟩
              intro env values x
              have hguard := finalizeGuard?_sound leaf.dynamic dynamic hg env values x
              have hbody := finalizeScore?_sound D hD leaf.body body hb env values x
              have hfill := finalizeForm?_sound D hD leaf.filler filler hf env
              simp only [BandScore.cont,hbody,hfill,OuterLeaf.cont,← hguard]

private structure OuterModeHeader where
  scalar : List (NativeRun FrozenForm)
  leaves : List OuterFrozenLeaf
  pool : FloorPool
  masks : List (HeadCompile.Run (List Bool))

private def outerModeHeader?
    (scalar : Bool → List ℤ → ℚ → ℚ → GExpr → List (HeadCompile.Run Form))
    (env : List ℤ) (lo hi : ℚ) (E : GExpr) : Option OuterModeHeader := do
  let (base,Es) := outerPeelMaxAcc E []
  if Es.isEmpty then none else do
    let (leaves,pool) ← outerReadLeaves? Es FloorPool.empty
    let baseRuns := scalar false env lo hi base
    let pool' := outerIncludeScalar baseRuns pool
    let baseFrozen ← outerFreezeScalar? pool'.denominator env baseRuns
    let leavesFrozen ← leaves.mapM (outerFinalizeLeaf? pool'.denominator)
    let masks := outerMaskBands env lo hi (leavesFrozen.map OuterFrozenLeaf.physical)
    pure ⟨baseFrozen,leavesFrozen,pool',masks⟩

private def outerCandidate (env : List ℤ) (values : ℕ → ℤ) (lo hi : NativePoint)
    (active : Bool) (leaf : OuterFrozenLeaf) : List (NativeRun FrozenForm) :=
  if active then leaf.active.run env values lo hi
  else NativeRun.single lo hi (leaf.filler.freeze env)

private def OuterLeafCorrect (D : ℕ) (pool : FloorPool) (E : GExpr)
    (leaf : OuterFrozenLeaf) : Prop :=
  (∀ (env : List ℤ) (values : ℕ → ℤ) (x : ℝ), x≠0 →
    outerGuardValue leaf.physical env x → pool.Ready values env x →
    leaf.active.cont D env values x=E.contAt env x) ∧
  (∀ (env : List ℤ) (x : ℝ), x≠0 → ¬outerGuardValue leaf.physical env x →
    formValue (leaf.filler.payload D env) x=E.contAt env x)

private theorem outerFinalizeLeaf?_semantic (D : ℕ) (hD : 0<D)
    (pool : FloorPool) (E : GExpr) (raw : OuterLeaf) (leaf : OuterFrozenLeaf)
    (hf : outerFinalizeLeaf? D raw=some leaf)
    (hs : ∀ (values : ℕ → ℤ) (env : List ℤ) (x : ℝ),pool.Ready values env x →
      x≠0 → E.contAt env x=raw.maskedCont env values x) :
    OuterLeafCorrect D pool E leaf := by
  obtain ⟨hphys,hactive,hfill⟩ := outerFinalizeLeaf?_correct D hD raw leaf hf
  constructor
  · intro env values x hx hon hready
    have hp : ∀ g∈raw.physical,g.cont env x :=
      (outerPhysicalGuard_value raw.physical env x).mp (hphys ▸ hon)
    rw [hactive,hs values env x hready hx]
    simp only [OuterLeaf.maskedCont,ite_eq_left hp]
  · intro env x hx hoff
    have hp : ¬∀ g∈raw.physical,g.cont env x := by
      intro hp
      exact hoff (hphys ▸ (outerPhysicalGuard_value raw.physical env x).mpr hp)
    rw [hfill,hs (outerActualFloors pool env x) env x (outerActualFloors_ready pool env x) hx]
    simp only [OuterLeaf.maskedCont,ite_eq_right hp]

private theorem outerFinalizeLeaves_semantic (D : ℕ) (hD : 0<D)
    (pool : FloorPool) (Es : List GExpr) (raws : List OuterLeaf)
    (hs : List.Forall₂ (fun E raw => ∀ (values : ℕ → ℤ) (env : List ℤ) (x : ℝ),
      pool.Ready values env x → x≠0 → E.contAt env x=raw.maskedCont env values x) Es raws)
    (leaves : List OuterFrozenLeaf)
    (hf : raws.mapM (outerFinalizeLeaf? D)=some leaves) :
    List.Forall₂ (OuterLeafCorrect D pool) Es leaves := by
  induction hs generalizing leaves with
  | nil =>
      have he : ([] : List OuterFrozenLeaf)=leaves := by simpa using hf
      subst leaves
      exact List.Forall₂.nil
  | @cons E raw Es raws hhead htail ih =>
      cases hh : outerFinalizeLeaf? D raw with
      | none => simp [List.mapM_cons,hh] at hf
      | some leaf =>
          cases ht : raws.mapM (outerFinalizeLeaf? D) with
          | none => simp [List.mapM_cons,hh,ht] at hf
          | some tail =>
              have he : leaf::tail=leaves := by simpa [List.mapM_cons,hh,ht] using hf
              subst leaves
              exact List.Forall₂.cons
                (outerFinalizeLeaf?_semantic D hD pool E raw leaf hh hhead) (ih tail ht)

private theorem outerCandidate_correct (D : ℕ) (hD : 0<D) (pool : FloorPool)
    (E : GExpr) (leaf : OuterFrozenLeaf) (hs : OuterLeafCorrect D pool E leaf)
    (env : List ℤ) (values : ℕ → ℤ) (lo hi : NativePoint) (hlo : 0<lo.value)
    (active : Bool)
    (hmask : ∀ x : ℝ,x∈Set.Ioo (lo.value:ℝ) (hi.value:ℝ) →
      (active=true ↔ outerGuardValue leaf.physical env x))
    (hready : active=true → ∀ x : ℝ,x∈Set.Ioo (lo.value:ℝ) (hi.value:ℝ) →
      pool.Ready values env x) :
    GExpr.ChartCompile.Correct E env lo.value hi.value
      ((outerCandidate env values lo hi active leaf).map (FrozenForm.emit D)) := by
  cases active with
  | true =>
      have hp := BandScore.run_partition D hD leaf.active env values lo hi
      refine ⟨hp,Filter.Eventually.of_forall ?_⟩
      intro x r hr hx
      have hwin := hp.active r hr x hx
      obtain ⟨r',hr',rfl⟩ := List.mem_map.mp hr
      have hx0 : x≠0 := ne_of_gt ((Rat.cast_pos.mpr hlo).trans hwin.1)
      exact (BandScore.run_sound D hD leaf.active env values lo hi r' hr' x hx).trans
        (hs.1 env values x hx0 ((hmask x hwin).mp rfl) (hready rfl x hwin))
  | false =>
      change GExpr.ChartCompile.Correct E env lo.value hi.value
        ((NativeRun.single lo hi (leaf.filler.freeze env)).map (FrozenForm.emit D))
      rw [FrozenForm.single_emit]
      have hp := HeadCompile.single_partition lo.value hi.value ((leaf.filler.freeze env).payload D)
      refine ⟨hp,Filter.Eventually.of_forall ?_⟩
      intro x r hr hx
      have hwin := hp.active r hr x hx
      have hx0 : x≠0 := ne_of_gt ((Rat.cast_pos.mpr hlo).trans hwin.1)
      have hoff : ¬outerGuardValue leaf.physical env x := by
        intro hon
        have he := (hmask x hwin).mpr hon
        cases he
      have hv := HeadCompile.single_value lo.value hi.value ((leaf.filler.freeze env).payload D) r hr
      rw [hv]
      exact hs.2 env x hx0 hoff

private def outerFoldCandidates (env : List ℤ) (values : ℕ → ℤ)
    (lo hi : NativePoint) (masks : List Bool) (leaves : List OuterFrozenLeaf)
    (acc : List (NativeRun FrozenForm)) : List (NativeRun FrozenForm) :=
  match leaves with
  | [] => acc
  | leaf::rest =>
      let candidate := outerCandidate env values lo hi (masks.headD false) leaf
      outerFoldCandidates env values lo hi masks.tail rest
        (FrozenForm.extrema false acc candidate)
termination_by structural leaves -- kernel-ok: structural recursion on prepared leaf records

private def outerCandidates (env : List ℤ) (values : ℕ → ℤ)
    (lo hi : NativePoint) (masks : List Bool) (leaves : List OuterFrozenLeaf) :
    List (NativeRun FrozenForm) :=
  match leaves with
  | [] => []
  | leaf::rest => outerFoldCandidates env values lo hi masks.tail rest
      (outerCandidate env values lo hi (masks.headD false) leaf)

private theorem outerFoldCandidates_correct (D : ℕ) (hD : 0<D) (pool : FloorPool)
    (env : List ℤ) (values : ℕ → ℤ) (lo hi : NativePoint) (hlo : 0<lo.value)
    (Es : List GExpr) (leaves : List OuterFrozenLeaf)
    (hs : List.Forall₂ (OuterLeafCorrect D pool) Es leaves)
    (masks : List Bool)
    (hm : List.Forall₂ (fun b leaf => ∀ x : ℝ,
      x∈Set.Ioo (lo.value:ℝ) (hi.value:ℝ) →
      (b=true ↔ outerGuardValue leaf.physical env x)) masks leaves)
    (hr : ∀ b∈masks,b=true → ∀ x : ℝ,
      x∈Set.Ioo (lo.value:ℝ) (hi.value:ℝ) → pool.Ready values env x)
    (base : GExpr) (acc : List (NativeRun FrozenForm))
    (ha : GExpr.ChartCompile.Correct base env lo.value hi.value (acc.map (FrozenForm.emit D))) :
    GExpr.ChartCompile.Correct (Es.foldl GExpr.max base) env lo.value hi.value
      ((outerFoldCandidates env values lo hi masks leaves acc).map (FrozenForm.emit D)) := by
  induction hs generalizing masks base acc with
  | nil => exact ha
  | @cons E leaf Es leaves hhead htail ih =>
      cases hm with
      | @cons b _ bs _ hmask hm =>
          have hc := outerCandidate_correct D hD pool E leaf hhead env values lo hi hlo b hmask
            (hr b (by simp))
          have he : GExpr.ChartCompile.Correct (.max base E) env lo.value hi.value
              ((FrozenForm.extrema false acc (outerCandidate env values lo hi b leaf)).map
                (FrozenForm.emit D)) := by
            rw [FrozenForm.extrema_emit D hD]
            exact GExpr.ChartCompile.extrema_correct false base E env lo.value hi.value
              (acc.map (FrozenForm.emit D))
              ((outerCandidate env values lo hi b leaf).map (FrozenForm.emit D)) ha hc
          exact ih bs hm (fun c hc => hr c (by simp [hc])) (.max base E)
            (FrozenForm.extrema false acc (outerCandidate env values lo hi b leaf)) he

private theorem outerCandidates_correct (D : ℕ) (hD : 0<D) (pool : FloorPool)
    (env : List ℤ) (values : ℕ → ℤ) (lo hi : NativePoint) (hlo : 0<lo.value)
    (E : GExpr) (Es : List GExpr) (leaf : OuterFrozenLeaf) (leaves : List OuterFrozenLeaf)
    (hs : List.Forall₂ (OuterLeafCorrect D pool) (E::Es) (leaf::leaves))
    (b : Bool) (bs : List Bool)
    (hm : List.Forall₂ (fun b leaf => ∀ x : ℝ,
      x∈Set.Ioo (lo.value:ℝ) (hi.value:ℝ) →
      (b=true ↔ outerGuardValue leaf.physical env x)) (b::bs) (leaf::leaves))
    (hr : ∀ c∈b::bs,c=true → ∀ x : ℝ,
      x∈Set.Ioo (lo.value:ℝ) (hi.value:ℝ) → pool.Ready values env x) :
    GExpr.ChartCompile.Correct (Es.foldl GExpr.max E) env lo.value hi.value
      ((outerCandidates env values lo hi (b::bs) (leaf::leaves)).map (FrozenForm.emit D)) := by
  cases hs with
  | cons hhead htail =>
      cases hm with
      | cons hmask hm =>
          exact outerFoldCandidates_correct D hD pool env values lo hi hlo Es leaves htail bs hm
            (fun c hc => hr c (by simp [hc])) E
            (outerCandidate env values lo hi b leaf)
            (outerCandidate_correct D hD pool E leaf hhead env values lo hi hlo b hmask
              (hr b (by simp)))

/- Proof-only labels retain the original native endpoints through refinement. -/
private def outerNativeIndex {α : Type} (r : NativeRun α) :
    HeadCompile.Run (NativeRun α) := ⟨r.lower.value,r.upper.value,r⟩

private theorem outerNativeIndex_partition {α : Type} (lo hi : ℚ)
    (bands : List (NativeRun α))
    (hp : HeadCompile.Run.Partition lo hi (bands.map NativeRun.emit)) :
    HeadCompile.Run.Partition lo hi (bands.map outerNativeIndex) := by
  constructor
  · simpa only [HeadCompile.Run.Ordered,List.pairwise_map,outerNativeIndex,NativeRun.emit]
      using hp.ordered
  · intro r hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    exact hp.bounds b.emit (List.mem_map.mpr ⟨b,hb,rfl⟩)
  · filter_upwards [hp.covers] with x hx hwin
    obtain ⟨r,hr,ha⟩ := hx hwin
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    exact ⟨outerNativeIndex b,List.mem_map.mpr ⟨b,hb,rfl⟩,ha⟩

private theorem outerNativeRefine_correct {α : Type} (E : GExpr) (env : List ℤ)
    (lo hi : ℚ) (bands : List (NativeRun α))
    (parts : NativeRun α → List (HeadCompile.Run Form))
    (hp : HeadCompile.Run.Partition lo hi (bands.map NativeRun.emit))
    (hs : ∀ b∈bands,GExpr.ChartCompile.Correct E env b.lower.value b.upper.value (parts b)) :
    GExpr.ChartCompile.Correct E env lo hi (bands.flatMap parts) := by
  have h := outerRefine_correct E env lo hi (bands.map outerNativeIndex)
    (fun p => parts p.value) (outerNativeIndex_partition lo hi bands hp) (by
      intro p hp
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
      exact hs b hb)
  simpa only [List.flatMap_map,Function.comp_def,outerNativeIndex] using h

private theorem outerMaskRelations (leaves : List OuterFrozenLeaf) (masks : List Bool)
    (env : List ℤ) (P : ℝ → Prop) (hne : ∃ x,P x)
    (h : ∀ x,P x → List.Forall₂
      (fun b g => b=true ↔ outerGuardValue g env x) masks
      (leaves.map OuterFrozenLeaf.physical)) :
    List.Forall₂ (fun b leaf => ∀ x,P x →
      (b=true ↔ outerGuardValue leaf.physical env x)) masks leaves := by
  induction leaves generalizing masks with
  | nil =>
      obtain ⟨x,hx⟩ := hne
      cases h x hx
      exact List.Forall₂.nil
  | cons leaf leaves ih =>
      cases masks with
      | nil =>
          obtain ⟨x,hx⟩ := hne
          cases h x hx
      | cons b bs =>
          refine List.Forall₂.cons ?_ (ih bs ?_)
          · intro x hx
            cases h x hx with
            | cons hh ht => exact hh
          · intro x hx
            cases h x hx with
            | cons hh ht => exact ht

private theorem outerFold_cont (Es : List GExpr) (base : GExpr) (env : List ℤ) (x : ℝ) :
    (Es.foldl GExpr.max base).contAt env x=
      (Es.map (fun E => E.contAt env x)).foldl Max.max (base.contAt env x) := by
  induction Es generalizing base with
  | nil => rfl
  | cons E Es ih => exact ih (.max base E)

private theorem outerMax_fold (a b : ℝ) (xs : List ℝ) :
    Max.max a (xs.foldl Max.max b)=xs.foldl Max.max (Max.max a b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons c xs ih =>
      simp only [List.foldl_cons,ih,max_assoc]

private theorem outerMaxFold_cont (A B : GExpr) (Es : List GExpr)
    (env : List ℤ) (x : ℝ) :
    (.max A (Es.foldl GExpr.max B) : GExpr).contAt env x=
      (Es.foldl GExpr.max (.max A B)).contAt env x := by
  simp only [GExpr.contAt,outerFold_cont]
  exact outerMax_fold (A.contAt env x) (B.contAt env x) (Es.map (fun E => E.contAt env x))

/- Inactive control domains do not call floorVector. Each completed live band
List is frozen exactly once and indexed reads are shared by all leaf bodies. -/
private def outerPivots (env : List ℤ) (header : OuterModeHeader) :
    List (NativeRun FrozenForm) :=
  header.masks.flatMap fun control =>
    if control.value.any id then
      (floorVector env control.lower control.upper header.pool.fields).flatMap fun band =>
        let values := band.value.toArray
        outerCandidates env (readFloor values) band.lower band.upper control.value header.leaves
    else outerCandidates env (fun _ => 0)
      (NativePoint.ofRat control.lower) (NativePoint.ofRat control.upper)
      control.value header.leaves

private def outerRunMode (env : List ℤ) (header : OuterModeHeader) :
    List (HeadCompile.Run Form) :=
  (FrozenForm.extrema false header.scalar (outerPivots env header)).map
    (FrozenForm.emit header.pool.denominator)

private theorem outerPivots_correct (env : List ℤ) (lo hi : ℚ) (hlo : 0<lo)
    (header : OuterModeHeader) (E : GExpr) (Es : List GExpr)
    (leaf : OuterFrozenLeaf) (leaves : List OuterFrozenLeaf)
    (hleaves : header.leaves=leaf::leaves)
    (hs : List.Forall₂ (OuterLeafCorrect header.pool.denominator header.pool)
      (E::Es) (leaf::leaves))
    (hmasks : header.masks=outerMaskBands env lo hi (header.leaves.map OuterFrozenLeaf.physical)) :
    GExpr.ChartCompile.Correct (Es.foldl GExpr.max E) env lo hi
      ((outerPivots env header).map (FrozenForm.emit header.pool.denominator)) := by
  let D := header.pool.denominator
  have hD : 0<D := header.pool.denPositive
  have hp := outerMaskBands_partition env lo hi hlo (header.leaves.map OuterFrozenLeaf.physical)
  rw [← hmasks] at hp
  have h := outerRefine_correct (Es.foldl GExpr.max E) env lo hi header.masks
    (fun control => (if control.value.any id then
      (floorVector env control.lower control.upper header.pool.fields).flatMap fun band =>
        outerCandidates env (readFloor band.value.toArray) band.lower band.upper
          control.value header.leaves
      else outerCandidates env (fun _ => 0)
        (NativePoint.ofRat control.lower) (NativePoint.ofRat control.upper)
        control.value header.leaves).map (FrozenForm.emit D)) hp (by
      intro control hc
      have hb := hp.bounds control hc
      have hcl : 0<control.lower := hlo.trans_le hb.1
      have hcontrol : ∀ x : ℝ,x∈Set.Ioo (control.lower:ℝ) (control.upper:ℝ) →
          List.Forall₂ (fun b g => b=true ↔ outerGuardValue g env x) control.value
            (header.leaves.map OuterFrozenLeaf.physical) := by
        intro x hx
        exact outerMaskBands_value env lo hi hlo _ control (hmasks ▸ hc) x hx
      have hn : ∃ x : ℝ,x∈Set.Ioo (control.lower:ℝ) (control.upper:ℝ) := by
        refine ⟨((control.lower:ℝ)+(control.upper:ℝ))/2,?_⟩
        have hlt : (control.lower:ℝ)<(control.upper:ℝ) := Rat.cast_lt.mpr hb.2.1
        constructor <;> linarith
      cases ha : control.value.any id with
      | false =>
          simp only [ha,Bool.false_eq_true,ite_false]
          have hm := outerMaskRelations header.leaves control.value env _ hn hcontrol
          rw [hleaves] at hm
          obtain ⟨b,bs,hhead,htail,hv⟩ := List.forall₂_cons_right_iff.mp hm
          have hcand := outerCandidates_correct D hD header.pool env (fun _ => 0)
            (NativePoint.ofRat control.lower) (NativePoint.ofRat control.upper)
            (by simpa only [NativePoint.ofRat_value] using hcl) E Es leaf leaves hs b bs
            (by simpa only [NativePoint.ofRat_value] using (List.Forall₂.cons hhead htail)) (by
              intro c hc hcTrue x hx
              have he : (b::bs).any id=true := List.any_eq_true.mpr ⟨c,hc,hcTrue⟩
              rw [← hv,ha] at he
              cases he)
          simpa only [hleaves,hv,NativePoint.ofRat_value] using hcand
      | true =>
          simp only [ha,ite_true,List.map_flatMap]
          have hfp := floorVector_partition env control.lower control.upper hcl header.pool.fields
          apply outerNativeRefine_correct (Es.foldl GExpr.max E) env control.lower control.upper
            (floorVector env control.lower control.upper header.pool.fields)
            (fun band => (outerCandidates env (readFloor band.value.toArray) band.lower band.upper
              control.value header.leaves).map (FrozenForm.emit D)) hfp
          intro band hband
          have hbb := hfp.bounds band.emit (List.mem_map.mpr ⟨band,hband,rfl⟩)
          have hbl : 0<band.lower.value := hcl.trans_le hbb.1
          have hwin : ∀ x : ℝ,x∈Set.Ioo (band.lower.value:ℝ) (band.upper.value:ℝ) →
              x∈Set.Ioo (control.lower:ℝ) (control.upper:ℝ) := by
            intro x hx
            exact hfp.active band.emit (List.mem_map.mpr ⟨band,hband,rfl⟩) x hx
          have hbn : ∃ x : ℝ,x∈Set.Ioo (band.lower.value:ℝ) (band.upper.value:ℝ) := by
            refine ⟨((band.lower.value:ℝ)+(band.upper.value:ℝ))/2,?_⟩
            have hlt : (band.lower.value:ℝ)<(band.upper.value:ℝ) := Rat.cast_lt.mpr hbb.2.1
            constructor <;> linarith
          have hm := outerMaskRelations header.leaves control.value env _ hbn
            (fun x hx => hcontrol x (hwin x hx))
          rw [hleaves] at hm
          obtain ⟨b,bs,hhead,htail,hv⟩ := List.forall₂_cons_right_iff.mp hm
          have hcand := outerCandidates_correct D hD header.pool env
            (readFloor band.value.toArray) band.lower band.upper hbl E Es leaf leaves hs b bs
            (List.Forall₂.cons hhead htail) (by
              intro c hc hcTrue x hx
              exact floorVector_ready env control.lower control.upper header.pool band hband x hx
                ((Rat.cast_pos.mpr hbl).trans hx.1))
          simpa only [hleaves,hv] using hcand)
  simpa only [outerPivots,List.map_flatMap] using h

private def outerFlatForm? (env : List ℤ) : GExpr → Option Form
  | .affine a b _ => some ⟨a.eval env,b.eval env⟩
  | .choose _ (.affine a b _) (.affine c d _) =>
      if a.eval env=c.eval env ∧ b.eval env=d.eval env then some ⟨a.eval env,b.eval env⟩
      else none
  | _ => none

private theorem outerFlatForm?_sound (env : List ℤ) (E : GExpr) (f : Form)
    (h : outerFlatForm? env E=some f) : ∀ x : ℝ,formValue f x=E.contAt env x := by
  classical
  cases E with
  | affine a b off =>
      have he : (⟨a.eval env,b.eval env⟩ : Form)=f := by simpa [outerFlatForm?] using h
      rw [← he]
      intro x
      rfl
  | choose g A B =>
      cases A with
      | affine a b off =>
          cases B with
          | affine c d off' =>
              simp only [outerFlatForm?] at h
              split at h
              · rename_i hh
                have he : (⟨a.eval env,b.eval env⟩ : Form)=f := Option.some.inj h
                rw [← he]
                intro x
                by_cases hg : g.cont env x
                · simp only [GExpr.contAt,ite_eq_left hg,formValue]
                · simp only [GExpr.contAt,ite_eq_right hg,formValue,hh.1,hh.2]
              · contradiction
          | _ => simp [outerFlatForm?] at h
      | _ => simp [outerFlatForm?] at h
  | _ => simp [outerFlatForm?] at h

private theorem outerFlatForm?_correct (env : List ℤ) (lo hi : ℚ) (E : GExpr) (f : Form)
    (h : outerFlatForm? env E=some f) :
    GExpr.ChartCompile.Correct E env lo hi (HeadCompile.single lo hi f) := by
  refine ⟨HeadCompile.single_partition lo hi f,Filter.Eventually.of_forall ?_⟩
  intro x r hr _
  rw [HeadCompile.single_value lo hi f r hr]
  exact outerFlatForm?_sound env E f h x

private def outerControlGuard : Guard → Bool
  | .affine _ _ => true
  | .integer _ _ _ => false
  | .and a b | .or a b => outerControlGuard a && outerControlGuard b
  | .not a => outerControlGuard a

private def outerUseOrScalar
    (scalar : Bool → List ℤ → ℚ → ℚ → GExpr → List (HeadCompile.Run Form))
    (skip : Bool) (env : List ℤ) (lo hi : ℚ) (E : GExpr)
    (attempt : Option (List (HeadCompile.Run Form))) : List (HeadCompile.Run Form) :=
  match attempt with
  | some rs => rs
  | none => scalar skip env lo hi E

private theorem outerUseOrScalar_correct
    (scalar : Bool → List ℤ → ℚ → ℚ → GExpr → List (HeadCompile.Run Form))
    (hScalar : ∀ (E : GExpr) (skip : Bool) (env : List ℤ) (lo hi : ℚ),0<lo →
      GExpr.ChartCompile.Correct E env lo hi (scalar skip env lo hi E))
    (E : GExpr) (skip : Bool) (env : List ℤ) (lo hi : ℚ) (hlo : 0<lo)
    (attempt : Option (List (HeadCompile.Run Form)))
    (hAttempt : ∀ rs,attempt=some rs → GExpr.ChartCompile.Correct E env lo hi rs) :
    GExpr.ChartCompile.Correct E env lo hi (outerUseOrScalar scalar skip env lo hi E attempt) := by
  cases attempt with
  | none => exact hScalar E skip env lo hi hlo
  | some rs => exact hAttempt rs rfl

/- Only fixed outer control is traversed here. The additive right child must
be a validated flat form/zero marker; arbitrary counted sums stay opaque. -/
private def compile?
    (scalar : Bool → List ℤ → ℚ → ℚ → GExpr → List (HeadCompile.Run Form))
    (skip : Bool) (env : List ℤ) (lo hi : ℚ) (E : GExpr) :
    Option (List (HeadCompile.Run Form)) :=
  match outerModeHeader? scalar env lo hi E with
  | some header => some (outerRunMode env header)
  | none => match E with
    | .add A B =>
        match outerFlatForm? env B with
        | none => none
        | some f =>
            let rs := outerUseOrScalar scalar false env lo hi A (compile? scalar false env lo hi A)
            some (HeadCompile.Run.overlay addForms rs (HeadCompile.single lo hi f))
    | .min A B => some (HeadCompile.extrema true
        (outerUseOrScalar scalar false env lo hi A (compile? scalar false env lo hi A))
        (outerUseOrScalar scalar false env lo hi B (compile? scalar false env lo hi B)))
    | .choose g A B =>
        match outerFlatForm? env E with
        | some f => some (HeadCompile.single lo hi f)
        | none =>
            if outerControlGuard g then
              some ((HeadCompile.Kernel.guardRuns env lo hi g).flatMap fun p =>
                if p.value then outerUseOrScalar scalar false env p.lower p.upper A
                  (compile? scalar false env p.lower p.upper A)
                else outerUseOrScalar scalar false env p.lower p.upper B
                  (compile? scalar false env p.lower p.upper B))
            else none
    | _ => none
termination_by structural E -- kernel-ok: structural recursion on fixed wrapper children

private theorem outerModeHeader?_spec
    (scalar : Bool → List ℤ → ℚ → ℚ → GExpr → List (HeadCompile.Run Form))
    (hScalar : ∀ (E : GExpr) (skip : Bool) (env : List ℤ) (lo hi : ℚ),0<lo →
      GExpr.ChartCompile.Correct E env lo hi (scalar skip env lo hi E))
    (E : GExpr) (env : List ℤ) (lo hi : ℚ) (hlo : 0<lo)
    (header : OuterModeHeader) (h : outerModeHeader? scalar env lo hi E=some header) :
    ∃ (base : GExpr) (Es : List GExpr), Es≠[] ∧ Es.foldl GExpr.max base=E ∧
      List.Forall₂ (OuterLeafCorrect header.pool.denominator header.pool) Es header.leaves ∧
      GExpr.ChartCompile.Correct base env lo hi
        (header.scalar.map (FrozenForm.emit header.pool.denominator)) ∧
      header.masks=outerMaskBands env lo hi (header.leaves.map OuterFrozenLeaf.physical) := by
  cases hp : outerPeelMaxAcc E [] with
  | mk base Es =>
      by_cases hempty : Es.isEmpty=true
      · simp [outerModeHeader?,hp,hempty] at h
      · cases hr : outerReadLeaves? Es FloorPool.empty with
        | none => simp [outerModeHeader?,hp,hempty,hr] at h
        | some leavesPool =>
            rcases leavesPool with ⟨raws,pool⟩
            let baseRuns := scalar false env lo hi base
            let out := outerIncludeScalar baseRuns pool
            cases hf : outerFreezeScalar? out.denominator env baseRuns with
            | none => simp [outerModeHeader?,hp,hempty,hr,baseRuns,out,hf] at h
            | some frozen =>
                cases hl : raws.mapM (outerFinalizeLeaf? out.denominator) with
                | none => simp [outerModeHeader?,hp,hempty,hr,baseRuns,out,hf,hl] at h
                | some leaves =>
                    have he : (⟨frozen,leaves,out,
                        outerMaskBands env lo hi (leaves.map OuterFrozenLeaf.physical)⟩ :
                        OuterModeHeader)=header := by
                      simpa [outerModeHeader?,hp,hempty,hr,baseRuns,out,hf,hl] using h
                    subst header
                    obtain ⟨hc,hext,hsem⟩ := outerReadLeaves?_correct Es FloorPool.empty raws pool hr
                      (by simp [FloorPool.Coherent,FloorPool.empty])
                    have hsemOut : List.Forall₂ (fun E raw => ∀ (values : ℕ → ℤ)
                        (env : List ℤ) (x : ℝ),out.Ready values env x → x≠0 →
                        E.contAt env x=raw.maskedCont env values x) Es raws := by
                      apply List.Forall₂.imp (fun E raw hh => ?_) hsem
                      intro values env x hv hx
                      apply hh values env x ?_ hx
                      change ∀ f∈pool.fields,values f.index=⌊f.operand.affine.cont env x⌋
                      have hfields : out.fields=pool.fields := outerIncludeScalar_fields baseRuns pool
                      simpa only [FloorPool.Ready,hfields] using hv
                    refine ⟨base,Es,?_,?_,outerFinalizeLeaves_semantic out.denominator out.denPositive
                      out Es raws hsemOut leaves hl,?_,rfl⟩
                    · intro hz
                      subst Es
                      exact hempty rfl
                    · have hb := outerPeelMaxAcc_rebuild E []
                      simpa only [hp,List.foldl_nil] using hb
                    · rw [outerFreezeScalar?_emit out.denominator out.denPositive env baseRuns frozen hf]
                      exact hScalar base false env lo hi hlo

private def OuterModeCorrect
    (scalar : Bool → List ℤ → ℚ → ℚ → GExpr → List (HeadCompile.Run Form)) : Prop :=
  ∀ (E : GExpr) (env : List ℤ) (lo hi : ℚ) (header : OuterModeHeader),0<lo →
    outerModeHeader? scalar env lo hi E=some header →
      GExpr.ChartCompile.Correct E env lo hi (outerRunMode env header)


private theorem outerMode_correct
    (scalar : Bool → List ℤ → ℚ → ℚ → GExpr → List (HeadCompile.Run Form))
    (hScalar : ∀ (E : GExpr) (skip : Bool) (env : List ℤ) (lo hi : ℚ),0<lo →
      GExpr.ChartCompile.Correct E env lo hi (scalar skip env lo hi E)) :
    OuterModeCorrect scalar := by
  intro original env lo hi header hlo hh
  obtain ⟨base,Es,hne,hrebuild,hsem,hbase,hmasks⟩ :=
    outerModeHeader?_spec scalar hScalar original env lo hi hlo header hh
  cases Es with
  | nil => exact False.elim (hne rfl)
  | cons E Es =>
      cases hl : header.leaves with
      | nil => rw [hl] at hsem; cases hsem
      | cons leaf leaves =>
          rw [hl] at hsem
          have hpiv := outerPivots_correct env lo hi hlo header E Es leaf leaves hl hsem hmasks
          have hmax := GExpr.ChartCompile.extrema_correct false base (Es.foldl GExpr.max E)
            env lo hi (header.scalar.map (FrozenForm.emit header.pool.denominator))
            ((outerPivots env header).map (FrozenForm.emit header.pool.denominator)) hbase hpiv
          rw [← FrozenForm.extrema_emit header.pool.denominator header.pool.denPositive] at hmax
          apply GExpr.ChartCompile.correct_congr (.max base (Es.foldl GExpr.max E)) original env lo hi
            (outerRunMode env header) hmax
          intro x
          rw [outerMaxFold_cont]
          exact congrArg (fun F : GExpr => F.contAt env x) hrebuild

private theorem compile?_correct_of_mode
    (scalar : Bool → List ℤ → ℚ → ℚ → GExpr → List (HeadCompile.Run Form))
    (hScalar : ∀ (E : GExpr) (skip : Bool) (env : List ℤ) (lo hi : ℚ),0<lo →
      GExpr.ChartCompile.Correct E env lo hi (scalar skip env lo hi E))
    (hMode : OuterModeCorrect scalar)
    (E : GExpr) (skip : Bool) (env : List ℤ) (lo hi : ℚ) (hlo : 0<lo)
    {rs : List (HeadCompile.Run Form)} (h : compile? scalar skip env lo hi E=some rs) :
    GExpr.ChartCompile.Correct E env lo hi rs := by
  classical
  induction E generalizing skip env lo hi rs with
  | add A B hA hB =>
      change (match outerFlatForm? env B with
        | none => none
        | some f => some (HeadCompile.Run.overlay addForms (outerUseOrScalar scalar false env lo hi A (compile? scalar false env lo hi A))
            (HeadCompile.single lo hi f)))=some rs at h
      cases hf : outerFlatForm? env B with
      | none => simp only [hf,reduceCtorEq] at h
      | some f =>
          have he : some (HeadCompile.Run.overlay addForms (outerUseOrScalar scalar false env lo hi A (compile? scalar false env lo hi A))
              (HeadCompile.single lo hi f))=some rs := by
            simpa only [hf] using h
          rw [← Option.some.inj he]
          exact GExpr.ChartCompile.add_correct A B env lo hi _ _
            (outerUseOrScalar_correct scalar hScalar A false env lo hi hlo
          (compile? scalar false env lo hi A) (fun out hout => hA false env lo hi hlo hout)) (outerFlatForm?_correct env lo hi B f hf)
  | min A B hA hB =>
      change some (HeadCompile.extrema true (outerUseOrScalar scalar false env lo hi A (compile? scalar false env lo hi A)) (outerUseOrScalar scalar false env lo hi B (compile? scalar false env lo hi B)))=some rs at h
      rw [← Option.some.inj h]
      exact GExpr.ChartCompile.extrema_correct true A B env lo hi _ _
        (outerUseOrScalar_correct scalar hScalar A false env lo hi hlo
          (compile? scalar false env lo hi A) (fun out hout => hA false env lo hi hlo hout)) (outerUseOrScalar_correct scalar hScalar B false env lo hi hlo
          (compile? scalar false env lo hi B) (fun out hout => hB false env lo hi hlo hout))
  | choose g A B hA hB =>
      change (match outerFlatForm? env (.choose g A B) with
        | some f => some (HeadCompile.single lo hi f)
        | none => if outerControlGuard g then some ((HeadCompile.Kernel.guardRuns env lo hi g).flatMap fun p =>
          if p.value then outerUseOrScalar scalar false env p.lower p.upper A
            (compile? scalar false env p.lower p.upper A)
          else outerUseOrScalar scalar false env p.lower p.upper B
            (compile? scalar false env p.lower p.upper B)) else none)=some rs at h
      cases hf : outerFlatForm? env (.choose g A B) with
      | some f =>
          have he : some (HeadCompile.single lo hi f)=some rs := by simpa only [hf] using h
          rw [← Option.some.inj he]
          exact outerFlatForm?_correct env lo hi (.choose g A B) f hf
      | none =>
          cases hg : outerControlGuard g with
          | false => simp only [hf,hg,Bool.false_eq_true,ite_false,reduceCtorEq] at h
          | true =>
              have he : some ((HeadCompile.Kernel.guardRuns env lo hi g).flatMap fun p =>
          if p.value then outerUseOrScalar scalar false env p.lower p.upper A
            (compile? scalar false env p.lower p.upper A)
          else outerUseOrScalar scalar false env p.lower p.upper B
            (compile? scalar false env p.lower p.upper B))=some rs := by simpa only [hf,hg,ite_true] using h
              rw [← Option.some.inj he]
              apply GExpr.ChartCompile.choose_correct g A B env lo hi hlo
              intro p hp
              have hpl : 0<p.lower := hlo.trans_le
                ((GExpr.ChartCompile.guard_partition env lo hi g hlo).bounds p hp).1
              cases hv : p.value with
              | false => simpa only [hv,Bool.false_eq_true,ite_false] using
                  (outerUseOrScalar_correct scalar hScalar B false env p.lower p.upper hpl
          (compile? scalar false env p.lower p.upper B) (fun out hout => hB false env p.lower p.upper hpl hout))
              | true => simpa only [hv,ite_true] using
                  (outerUseOrScalar_correct scalar hScalar A false env p.lower p.upper hpl
          (compile? scalar false env p.lower p.upper A) (fun out hout => hA false env p.lower p.upper hpl hout))
  | max A B hA hB =>
      cases hm : outerModeHeader? scalar env lo hi (.max A B) with
      | none => simp only [compile?,hm,reduceCtorEq] at h
      | some header =>
          have he : some (outerRunMode env header)=some rs := by simpa only [compile?,hm] using h
          rw [← Option.some.inj he]
          exact hMode (.max A B) env lo hi header hlo hm
  | affine a b off =>
      change (none : Option (List (HeadCompile.Run Form)))=some rs at h
      cases h
  | integer a =>
      change (none : Option (List (HeadCompile.Run Form)))=some rs at h
      cases h
  | scale c A hA =>
      change (none : Option (List (HeadCompile.Run Form)))=some rs at h
      cases h
  | indexScale c A hA =>
      change (none : Option (List (HeadCompile.Run Form)))=some rs at h
      cases h
  | sum l u body ih =>
      change (none : Option (List (HeadCompile.Run Form)))=some rs at h
      cases h
  | labels order body ih =>
      change (none : Option (List (HeadCompile.Run Form)))=some rs at h
      cases h
  | residue a =>
      change (none : Option (List (HeadCompile.Run Form)))=some rs at h
      cases h

private theorem compile?_correct
    (scalar : Bool → List ℤ → ℚ → ℚ → GExpr → List (HeadCompile.Run Form))
    (hScalar : ∀ (E : GExpr) (skip : Bool) (env : List ℤ) (lo hi : ℚ),0<lo →
      GExpr.ChartCompile.Correct E env lo hi (scalar skip env lo hi E))
    (E : GExpr) (skip : Bool) (env : List ℤ) (lo hi : ℚ) (hlo : 0<lo)
    {rs : List (HeadCompile.Run Form)} (h : compile? scalar skip env lo hi E=some rs) :
    GExpr.ChartCompile.Correct E env lo hi rs :=
  compile?_correct_of_mode scalar hScalar (outerMode_correct scalar hScalar) E skip env lo hi hlo h

#print axioms outerFinalizeLeaf?_semantic
#print axioms outerCandidate_correct
#print axioms outerFoldCandidates_correct
#print axioms outerNativeRefine_correct
#print axioms outerPivots_correct
#print axioms outerModeHeader?_spec
#print axioms outerMode_correct
#print axioms compile?_correct

#print axioms splitHeaderGuard?_correct
#print axioms outerReadLeaf?_correct
#print axioms outerReadLeaf?_inactive
#print axioms outerReadLeaves?_correct
#print axioms outerFreezeScalar?_emit
#print axioms outerFinalizeLeaf?_correct
#print axioms compile?_correct_of_mode

end GExpr.PivotDispatch
end CatalanCore.Uniform.Content.Generic.UR

