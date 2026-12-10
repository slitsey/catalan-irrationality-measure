module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntHead
public import CatalanCore.Uniform.Content.Machine.HeadCompileCorrectness

/-! # Beta lookup head, BH1: semantic validity of integer run lists

`ValidP φ lo hi rs` says that a plain run list is an ordered partition of `(lo, hi)` whose active
forms equal `φ` pointwise.  `ValidI` is the integer-run version (through `R.toRunF`).  The head
compiler of the shared lookup evaluator is a different run list from `compileAtI`'s (the declined
windows are split at the crossings of the guard table), so it cannot be compared run by run;
it is compared by validity.  This module proves that `compileAtI` is valid (from
`compileAtI_correct` and the plain soundness/partition theorems) and that the `choose` and
`sum` layers of `compileAtI` preserve validity for ANY body evaluator.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
open CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile (Run)
open CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile

/-- A plain run list is an ordered partition of `(lo, hi)` carrying the function `φ`. -/
def ValidP (φ : ℝ → ℝ) (lo hi : ℚ) (rs : List (Run Form)) : Prop :=
  Run.Partition lo hi rs ∧ ∀ r ∈ rs, ∀ x : ℝ, r.Active x → formValue r.value x = φ x

/-- The integer version, through `R.toRunF`. -/
def ValidI (D : ℕ) (φ : ℝ → ℝ) (lo hi : Pt) (rs : List (R F)) : Prop :=
  (∀ e ∈ rs, e.Ok) ∧ ValidP φ lo.toRat hi.toRat (rs.map (R.toRunF D))

theorem validP_congr {φ ψ : ℝ → ℝ} {lo hi : ℚ} {rs : List (Run Form)} (h : ValidP φ lo hi rs)
    (hφ : ∀ x : ℝ, (lo : ℝ) < x → x < (hi : ℝ) → φ x = ψ x) : ValidP ψ lo hi rs := by
  refine ⟨h.1, fun r hr x hx => ?_⟩
  have hb := h.1.bounds r hr
  have h1 : (lo : ℝ) ≤ r.lower := by exact_mod_cast hb.1
  have h2 : (r.upper : ℝ) ≤ hi := by exact_mod_cast hb.2.2
  rw [h.2 r hr x hx]
  exact hφ x (h1.trans_lt hx.1) (hx.2.trans_le h2)

theorem validI_congr {D : ℕ} {φ ψ : ℝ → ℝ} {lo hi : Pt} {rs : List (R F)} (h : ValidI D φ lo hi rs)
    (hφ : ∀ x : ℝ, (lo.toRat : ℝ) < x → x < (hi.toRat : ℝ) → φ x = ψ x) : ValidI D ψ lo hi rs :=
  ⟨h.1, validP_congr h.2 hφ⟩

/-- `compileAtI` is valid for the continuous expression. -/
theorem validI_of_compileAtI {D : ℕ} (hD : 0 < D) (E : GExpr) (env : List ℤ) (lo hi : Pt)
    (hl : lo.Ok) (hh : hi.Ok) (hpos : 0 < lo.toRat) (rs : List (R F))
    (h : compileAtI D env lo hi E = some rs) : ValidI D (fun x => E.contAt env x) lo hi rs := by
  obtain ⟨hok, hmap⟩ := compileAtI_correct hD E env lo hi hl hh rs h
  refine ⟨hok, ?_⟩
  rw [hmap, Kernel.compileAt_eq]
  exact ⟨compileAt_partition E env lo.toRat hi.toRat hpos,
    fun r hr x hx => compileAt_sound E env lo.toRat hi.toRat hpos r hr x hx⟩

/-- Replacing each live range of an indexed list by its own partition keeps the partition. -/
theorem partition_refine_key {γ α β : Type} (key : γ → Run α) (lo hi : ℚ) (xs : List γ)
    (f : γ → List (Run β)) (h : Run.Partition lo hi (xs.map key))
    (hf : ∀ p ∈ xs, Run.Partition (key p).lower (key p).upper (f p)) :
    Run.Partition lo hi (xs.flatMap f) := by
  refine ⟨?_, ?_, ?_⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun p hp => (hf p hp).ordered, ?_⟩
    have ho := List.pairwise_map.mp h.ordered
    apply List.Pairwise.imp_of_mem ?_ ho
    intro r s hr hs hrs a ha b hb
    exact ((hf r hr).bounds a ha).2.2.trans (hrs.trans ((hf s hs).bounds b hb).1)
  · intro a ha
    obtain ⟨r, hr, ha⟩ := List.mem_flatMap.mp ha
    have hb := (hf r hr).bounds a ha
    have hc := h.bounds (key r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
    exact ⟨hc.1.trans hb.1, hb.2.1, hb.2.2.trans hc.2.2⟩
  · have hall := Run.eventually_all_mem xs
      (fun r x => x ∈ Set.Ioo ((key r).lower : ℝ) ((key r).upper : ℝ) → ∃ a ∈ f r, a.Active x)
      (fun r hr => (hf r hr).covers)
    filter_upwards [h.covers, hall] with x hx hall hw
    obtain ⟨r', hr', hx⟩ := hx hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨a, ha, hx⟩ := hall r hr hx
    exact ⟨a, List.mem_flatMap.mpr ⟨r, hr, ha⟩, hx⟩

/-- `flatMapO` succeeded: every element succeeded. -/
theorem flatMapO_all_some {α : Type} (f : α → Option (List (R F))) :
    ∀ (xs : List α) (ys : List (R F)), flatMapO f xs = some ys → ∀ x ∈ xs, ∃ r, f x = some r
  | [], ys, _, x, hx => by simp at hx
  | a :: as, ys, h, x, hx => by
    simp only [flatMapO] at h
    cases hx' : f a with
    | none => simp [hx'] at h
    | some xa =>
      cases hy : flatMapO f as with
      | none => simp [hx', hy, bind, Option.bind] at h
      | some ya =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨xa, hx'⟩
        · exact flatMapO_all_some f as ya hy x hx

/-- The `choose` layer preserves validity (any branch evaluators). -/
theorem validI_choose {D : ℕ} (hD : 0 < D) (g : Guard) (φ φa φb : ℝ → ℝ)
    (fa fb : Pt → Pt → Option (List (R F))) (env : List ℤ) (lo hi : Pt)
    (hl : lo.Ok) (hh : hi.Ok) (hpos : 0 < lo.toRat)
    (hφ : ∀ x : ℝ, (g.cont env x → φ x = φa x) ∧ (¬ g.cont env x → φ x = φb x))
    (hfa : ∀ lo' hi' : Pt, lo'.Ok → hi'.Ok → 0 < lo'.toRat → ∀ rs, fa lo' hi' = some rs →
      ValidI D φa lo' hi' rs)
    (hfb : ∀ lo' hi' : Pt, lo'.Ok → hi'.Ok → 0 < lo'.toRat → ∀ rs, fb lo' hi' = some rs →
      ValidI D φb lo' hi' rs)
    (rs : List (R F))
    (h : flatMapO (fun p : R Bool => if p.val then fa p.lo p.hi else fb p.lo p.hi)
      (guardRunsI env lo hi g) = some rs) : ValidI D φ lo hi rs := by
  have hg := guardRunsI_ok env lo hi hl hh g
  have hP : Run.Partition lo.toRat hi.toRat ((guardRunsI env lo hi g).map R.toRun) := by
    rw [guardRunsI_toRun env lo hi hl hh g, Kernel.guardRuns_eq]
    exact guardRuns_partition env lo.toRat hi.toRat g hpos
  let br : R Bool → Option (List (R F)) := fun p => if p.val then fa p.lo p.hi else fb p.lo p.hi
  have hbr : ∀ p ∈ guardRunsI env lo hi g, ∀ r, br p = some r → ValidI D
      (if p.val then φa else φb) p.lo p.hi r := by
    intro p hp r hr
    have hpo := hg p hp
    have hb := hP.bounds p.toRun (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hp0 : 0 < p.lo.toRat := lt_of_lt_of_le hpos hb.1
    by_cases hv : p.val = true
    · simp only [br, hv, ite_true] at hr ⊢
      exact hfa p.lo p.hi hpo.1 hpo.2 hp0 r hr
    · simp only [br, hv, ite_false] at hr ⊢
      exact hfb p.lo p.hi hpo.1 hpo.2 hp0 r hr
  have hsp := flatMapO_spec (D := D) br
    (fun p => ((br p).map (fun r => r.map (R.toRunF D))).getD [])
    (guardRunsI env lo hi g) rs (by
      intro p hp r hr
      refine ⟨(hbr p hp r hr).1, ?_⟩
      simp [hr]) h
  have hall := flatMapO_all_some br (guardRunsI env lo hi g) rs h
  refine ⟨hsp.1, ?_⟩
  unfold ValidP
  rw [hsp.2]
  refine ⟨partition_refine_key R.toRun lo.toRat hi.toRat (guardRunsI env lo hi g) _ hP ?_, ?_⟩
  · intro p hp
    obtain ⟨c, hc⟩ := hall p hp
    have := (hbr p hp c hc).2.1
    simp only [hc, Option.map_some, Option.getD_some]
    exact this
  · intro r hr x hx
    obtain ⟨p, hp, hrp⟩ := List.mem_flatMap.mp hr
    obtain ⟨c, hc⟩ := hall p hp
    simp only [hc, Option.map_some, Option.getD_some] at hrp
    have hv := hbr p hp c hc
    have hform := hv.2.2 r hrp x hx
    have hb := hv.2.1.bounds r hrp
    have hpa : p.toRun.Active x := ⟨lt_of_le_of_lt (by exact_mod_cast hb.1) hx.1,
      lt_of_lt_of_le hx.2 (by exact_mod_cast hb.2.2)⟩
    have hmem : p.toRun ∈ GExpr.HeadCompile.guardRuns env lo.toRat hi.toRat g := by
      rw [← Kernel.guardRuns_eq, ← guardRunsI_toRun env lo hi hl hh g]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have hsd := guardRuns_sound env lo.toRat hi.toRat g hpos p.toRun hmem x hpa
    rw [hform]
    by_cases hpv : p.val = true
    · have hgc : g.cont env x := hsd.mp hpv
      simp only [hpv, ite_true]
      exact ((hφ x).1 hgc).symm
    · have hgc : ¬ g.cont env x := fun hc' => hpv (hsd.mpr hc')
      simp only [hpv, ite_false]
      exact ((hφ x).2 hgc).symm

/-- The `choose` layer of `compileAtI`, with the branch evaluators abstracted. -/
def chooseLayerI (g : Guard) (fa fb : Pt → Pt → Option (List (R F))) (env : List ℤ) (lo hi : Pt) :
    Option (List (R F)) :=
  flatMapO (fun p : R Bool => if p.val then fa p.lo p.hi else fb p.lo p.hi) (guardRunsI env lo hi g)

theorem compileAtI_choose_layer (D : ℕ) (g : Guard) (a b : GExpr) (env : List ℤ) (lo hi : Pt) :
    compileAtI D env lo hi (.choose g a b) =
      chooseLayerI g (fun l h => compileAtI D env l h a) (fun l h => compileAtI D env l h b) env lo hi := by
  simp only [compileAtI, chooseLayerI]

/-- The `sum` layer of `compileAtI`, with the body evaluator abstracted. -/
def sumLayerI (l h : IExpr) (bodyI : List ℤ → Pt → Pt → Option (List (R F))) (env : List ℤ)
    (lo hi : Pt) : Option (List (R F)) :=
  flatMapO (fun p : R (ℤ × ℤ) => foldlO (fun acc i => do
      let r ← bodyI (i :: env) p.lo p.hi
      some (overlay addF acc r)) (single p.lo p.hi ((0 : ℤ), (0 : ℤ)))
      (GExpr.indices p.val.1 p.val.2))
    (overlay Prod.mk (integerRunsI env lo hi l) (integerRunsI env lo hi h))

theorem compileAtI_sum_layer (D : ℕ) (l h : IExpr) (body : GExpr) (env : List ℤ) (lo hi : Pt) :
    compileAtI D env lo hi (.sum l h body) =
      sumLayerI l h (fun e a b => compileAtI D e a b body) env lo hi := by
  simp only [compileAtI, sumLayerI]

theorem foldlO_body_some (bodyI : List ℤ → Pt → Pt → Option (List (R F))) (env : List ℤ)
    (lo hi : Pt) : ∀ (order : List ℤ) (acc ys : List (R F)),
    foldlO (fun acc i => do
      let r ← bodyI (i :: env) lo hi
      some (overlay addF acc r)) acc order = some ys → ∀ i ∈ order, ∃ c, bodyI (i :: env) lo hi = some c
  | [], acc, ys, _, i, hi' => by simp at hi'
  | a :: as, acc, ys, h, i, hi' => by
    simp only [foldlO] at h
    cases hc : bodyI (a :: env) lo hi with
    | none => simp [hc, bind, Option.bind] at h
    | some c =>
      simp only [hc, bind, Option.bind] at h
      rcases List.mem_cons.mp hi' with rfl | hi'
      · exact ⟨c, hc⟩
      · exact foldlO_body_some bodyI env lo hi as _ ys h i hi'

/-- The `sum` layer preserves validity (any body evaluator). -/
theorem validI_sum {D : ℕ} (hD : 0 < D) (l h' : IExpr) (φ : ℝ → ℝ) (φb : ℤ → ℝ → ℝ)
    (bodyI : List ℤ → Pt → Pt → Option (List (R F))) (env : List ℤ) (lo hi : Pt)
    (hl : lo.Ok) (hh : hi.Ok) (hpos : 0 < lo.toRat)
    (hφ : ∀ x : ℝ, φ x = ((GExpr.indices (l.cont env x) (h'.cont env x)).map fun i => φb i x).sum)
    (hbody : ∀ (i : ℤ) (lo' hi' : Pt), lo'.Ok → hi'.Ok → 0 < lo'.toRat → ∀ rs,
      bodyI (i :: env) lo' hi' = some rs → ValidI D (φb i) lo' hi' rs)
    (rs : List (R F)) (h : sumLayerI l h' bodyI env lo hi = some rs) : ValidI D φ lo hi rs := by
  unfold sumLayerI at h
  have hL := integerRunsI_ok env lo hi hl hh l
  have hH := integerRunsI_ok env lo hi hl hh h'
  have hP := overlay_ok Prod.mk _ _ hL hH
  have hPl : Run.Partition lo.toRat hi.toRat
      ((overlay Prod.mk (integerRunsI env lo hi l) (integerRunsI env lo hi h')).map R.toRun) := by
    rw [overlay_toRun Prod.mk _ _ hL hH, integerRunsI_toRun env lo hi hl hh l,
      integerRunsI_toRun env lo hi hl hh h', Kernel.integerRuns_eq, Kernel.integerRuns_eq]
    exact Run.partition_overlay Prod.mk _ _ _ _ (integerRuns_partition env _ _ l hpos)
      (integerRuns_partition env _ _ h' hpos)
  let xs := overlay Prod.mk (integerRunsI env lo hi l) (integerRunsI env lo hi h')
  let parts : R (ℤ × ℤ) → ℤ → List (Run Form) := fun p i =>
    ((bodyI (i :: env) p.lo p.hi).map (fun r => r.map (R.toRunF D))).getD []
  let foldP : R (ℤ × ℤ) → List (Run Form) := fun p =>
    (GExpr.indices p.val.1 p.val.2).foldl (fun acc i => Run.overlay addForms acc (parts p i))
      (GExpr.HeadCompile.single p.lo.toRat p.hi.toRat ⟨0, 0⟩)
  have hbodyOf : ∀ p ∈ xs, ∀ i c, bodyI (i :: env) p.lo p.hi = some c →
      ValidI D (φb i) p.lo p.hi c ∧ 0 < p.lo.toRat := by
    intro p hp i c hc
    have hpo := hP p hp
    have hb := hPl.bounds p.toRun (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hp0 : 0 < p.lo.toRat := lt_of_lt_of_le hpos hb.1
    exact ⟨hbody i p.lo p.hi hpo.1 hpo.2 hp0 c hc, hp0⟩
  have hsp := flatMapO_spec (D := D) _ foldP xs rs (by
    intro p hp r hr
    have hpo := hP p hp
    have hinit : ∀ e ∈ single p.lo p.hi ((0 : ℤ), (0 : ℤ)), e.Ok := single_ok _ _ _ hpo.1 hpo.2
    exact foldlO_spec (D := D) _ (fun acc i => Run.overlay addForms acc (parts p i))
      (GExpr.indices p.val.1 p.val.2) (by
        intro i _ acc r' hacc hr'
        cases hc : bodyI (i :: env) p.lo p.hi with
        | none => simp [hc, bind, Option.bind] at hr'
        | some c =>
          simp only [hc, bind, Option.bind] at hr'
          have h'' : overlay addF acc c = r' := Option.some.inj hr'
          subst h''
          have hco := (hbodyOf p hp i c hc).1
          refine ⟨overlay_ok _ _ _ hacc hco.1, ?_⟩
          rw [overlay_toRunF addF addForms (addF_spec D) acc c hacc hco.1]
          simp [parts, hc]) _ _ hinit hr
      |> fun hh => ⟨hh.1, by
        rw [hh.2, single_toRunF hD p.lo p.hi hpo.1 hpo.2, zeroF_spec]⟩) h
  have hall := flatMapO_all_some _ xs rs h
  refine ⟨hsp.1, ?_⟩
  unfold ValidP
  rw [hsp.2]
  -- the fold of each window
  have hfoldPart : ∀ p ∈ xs, Run.Partition p.lo.toRat p.hi.toRat (foldP p) ∧
      ∀ i ∈ GExpr.indices p.val.1 p.val.2, ∃ c, bodyI (i :: env) p.lo p.hi = some c := by
    intro p hp
    obtain ⟨r, hr⟩ := hall p hp
    have hsome := foldlO_body_some bodyI env p.lo p.hi _ _ r hr
    refine ⟨?_, hsome⟩
    exact Run.partition_fold addForms p.lo.toRat p.hi.toRat (parts p) _ _
      (single_partition _ _ _) (fun i hi' => by
        obtain ⟨c, hc⟩ := hsome i hi'
        simp only [parts, hc, Option.map_some, Option.getD_some]
        exact (hbodyOf p hp i c hc).1.2.1)
  refine ⟨partition_refine_key R.toRun lo.toRat hi.toRat xs foldP hPl
    (fun p hp => (hfoldPart p hp).1), ?_⟩
  intro r hr x hx
  obtain ⟨p, hp, hrp⟩ := List.mem_flatMap.mp hr
  obtain ⟨hpart, hsome⟩ := hfoldPart p hp
  have hb := hpart.bounds r hrp
  have hpa : p.toRun.Active x := ⟨lt_of_le_of_lt (by exact_mod_cast hb.1) hx.1,
    lt_of_lt_of_le hx.2 (by exact_mod_cast hb.2.2)⟩
  have hz : ∀ a ∈ GExpr.HeadCompile.single p.lo.toRat p.hi.toRat (⟨0, 0⟩ : Form), a.Active x →
      formValue a.value x = 0 := by
    intro a ha _
    rw [single_value _ _ _ a ha]
    simp [formValue]
  have hfs := foldForms_sound (parts p) (GExpr.indices p.val.1 p.val.2) (fun i => φb i x)
    (GExpr.HeadCompile.single p.lo.toRat p.hi.toRat (⟨0, 0⟩ : Form)) 0 x hz (by
      intro i hi' r' hr' hx'
      obtain ⟨c, hc⟩ := hsome i hi'
      simp only [parts, hc, Option.map_some, Option.getD_some] at hr'
      exact ((hbodyOf p hp i c hc).1.2.2 r' hr' x hx')) r hrp hx
  have hpm : p.toRun ∈ GExpr.HeadCompile.Run.overlay Prod.mk
      (GExpr.HeadCompile.integerRuns env lo.toRat hi.toRat l)
      (GExpr.HeadCompile.integerRuns env lo.toRat hi.toRat h') := by
    have : xs.map R.toRun = GExpr.HeadCompile.Run.overlay Prod.mk
        (GExpr.HeadCompile.integerRuns env lo.toRat hi.toRat l)
        (GExpr.HeadCompile.integerRuns env lo.toRat hi.toRat h') := by
      show (overlay Prod.mk (integerRunsI env lo hi l) (integerRunsI env lo hi h')).map R.toRun = _
      rw [overlay_toRun Prod.mk _ _ hL hH, integerRunsI_toRun env lo hi hl hh l,
        integerRunsI_toRun env lo hi hl hh h', Kernel.integerRuns_eq, Kernel.integerRuns_eq]
    rw [← this]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨a, ha', b, hb', hpab⟩ := Run.overlay_sound Prod.mk _ _ p.toRun hpm
  have hpair := Run.overlap_active Prod.mk a b p.toRun hpab x hpa
  have e1 : p.val.1 = l.cont env x := by
    have : p.toRun.value = p.val := rfl
    rw [← this, hpair.2.2]
    exact integerRuns_sound env lo.toRat hi.toRat l hpos a ha' x hpair.1
  have e2 : p.val.2 = h'.cont env x := by
    have : p.toRun.value = p.val := rfl
    rw [← this, hpair.2.2]
    exact integerRuns_sound env lo.toRat hi.toRat h' hpos b hb' x hpair.2.1
  rw [hφ x, ← e1, ← e2]
  simpa using hfs

/-! ### The head value of a valid run list -/

open MeasureTheory Set in
theorem headDensity_zero_outside' (lo hi : ℚ) (head : List GuardedAffineTerm)
    {x : ℝ} (hx : x ∉ Ioo (lo : ℝ) (hi : ℝ)) :
    guardedAffineDensity .direct (guardedAffineEmit lo hi head) x = 0 := by
  unfold guardedAffineDensity
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  obtain ⟨hl, _, hr⟩ := guardedAffineEmit_bounds lo hi head hp
  have hl' : (lo : ℝ) ≤ (p.lower : ℝ) := by exact_mod_cast hl
  have hr' : (p.upper : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hr
  have hn : x ∉ Ioo (p.lower : ℝ) (p.upper : ℝ) := fun hx' =>
    hx ⟨hl'.trans_lt hx'.1, hx'.2.trans_le hr'⟩
  simp [GuardedAffineInterval.density, GuardedCoordinate.physicalWindow, indicator_of_notMem hn]

open MeasureTheory Set in
/-- A valid run list emits the function `φ` almost everywhere on the window. -/
theorem emission_ae_of_validP {φ : ℝ → ℝ} {lo hi : ℚ} {rs : List (Run Form)}
    (h : ValidP φ lo hi rs) :
    φ =ᵐ[volume.restrict (Ioo (lo : ℝ) (hi : ℝ))]
      guardedAffineDensity .direct (guardedAffineEmit lo hi (rs.map term)) := by
  classical
  have hp := h.1
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [emittedDensity_direct_ae (rs.map term) lo hi, hp.covers]
    with x he hc hx
  obtain ⟨r, hr, hax⟩ := hc hx
  have hmap :
      ((rs.map term).map fun t =>
        if x ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard t.guards x then formValue t.form x else 0) =
      (rs.map fun a => if a.Active x then formValue a.value x else 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    change (if x ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard (term a).guards x
      then formValue (term a).form x else 0) = _
    rw [term_guard_iff]
    simp only [hx, true_and]
    rfl
  have he' := he.trans (congrArg List.sum hmap)
  have hs := Run.sum_active_eq rs hp.ordered x (fun a => formValue a.value x) r hr hax
  exact ((he'.trans hs).trans (h.2 r hr x hax)).symm

open MeasureTheory Set in
/-- Two valid run lists for the same function have the same head value. -/
theorem headValue_eq_of_validP {φ : ℝ → ℝ} {lo hi : ℚ} {rs1 rs2 : List (Run Form)}
    (h1 : ValidP φ lo hi rs1) (h2 : ValidP φ lo hi rs2) :
    guardedAffineValue .direct (guardedAffineEmit lo hi (rs1.map term)) =
      guardedAffineValue .direct (guardedAffineEmit lo hi (rs2.map term)) := by
  have e1 := emission_ae_of_validP h1
  have e2 := emission_ae_of_validP h2
  have hae := e1.symm.trans e2
  have i1 := guardedAffine_integrable_eval .direct (guardedAffineEmit lo hi (rs1.map term))
    (by intro t _ h; cases h)
  have i2 := guardedAffine_integrable_eval .direct (guardedAffineEmit lo hi (rs2.map term))
    (by intro t _ h; cases h)
  have hz1 : ∀ x ∉ Ioo (lo : ℝ) (hi : ℝ),
      guardedAffineDensity .direct (guardedAffineEmit lo hi (rs1.map term)) x = 0 :=
    fun x hx => headDensity_zero_outside' lo hi _ hx
  have hz2 : ∀ x ∉ Ioo (lo : ℝ) (hi : ℝ),
      guardedAffineDensity .direct (guardedAffineEmit lo hi (rs2.map term)) x = 0 :=
    fun x hx => headDensity_zero_outside' lo hi _ hx
  have s1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) hz1
  have s2 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) hz2
  have hcast : ((guardedAffineValue .direct (guardedAffineEmit lo hi (rs1.map term)) : ℚ) : ℝ) =
      ((guardedAffineValue .direct (guardedAffineEmit lo hi (rs2.map term)) : ℚ) : ℝ) := by
    rw [← i1.2, ← i2.2, ← s1, ← s2]
    exact setIntegral_congr_ae measurableSet_Ioo (by
      have := (ae_restrict_iff' measurableSet_Ioo).mp hae
      filter_upwards [this] with x hx hxm using hx hxm)
  exact_mod_cast hcast

end CatalanCore.Uniform.Content.Generic.UR.IntEval
