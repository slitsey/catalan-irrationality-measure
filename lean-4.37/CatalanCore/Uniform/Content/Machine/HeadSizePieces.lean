module

public import CatalanCore.Uniform.Content.Machine.HeadSizeFormula
public import CatalanCore.Uniform.Content.Machine.HeadCompileCorrectness

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity

theorem GExpr.HeadCompile.extremumRun_length (isMin : Bool) (p : Run (Form × Form)) :
    (extremumRun isMin p).length ≤ 2 := by
  have hs (lo hi : ℚ) (v : Form) : (single lo hi v).length ≤ 1 := by
    unfold single
    split <;> simp
  dsimp only [extremumRun]
  cases hc : crossing p.value.1 p.value.2 with
  | none => exact (hs _ _ _).trans (by decide)
  | some c =>
    simp only [hc]
    split
    · simp
    · exact (hs _ _ _).trans (by decide)

theorem GExpr.HeadCompile.extrema_length (isMin : Bool) (as bs : List (Run Form)) :
    (extrema isMin as bs).length ≤ 2*(as.length+bs.length-1) := by
  have h (ps : List (Run (Form × Form))) :
      (ps.flatMap (extremumRun isMin)).length ≤ 2*ps.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hp := extremumRun_length isMin p
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  exact (h _).trans (Nat.mul_le_mul_left 2 (Run.overlay_length_sub_one Prod.mk as bs))

end CatalanCore.Uniform.Content.Generic.UR

namespace CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile.PieceBound
open GuardedDensity

open MeasureTheory Set Filter

/-- Proof-only affine partition witness; this is never used by a head evaluator. -/
def guardPieces {α : Type} (lo hi : ℚ) (bs : List (List RootAtom × α)) : List (Run α) :=
  (bs.flatMap fun b => clipped lo hi b.1 b.2).mergeSort -- kernel-ok: proof-only partition witness, absent from the canonical evaluator definition graph.
    (fun r s => decide (r.lower ≤ s.lower))

theorem guardPieces_mem {α : Type} (lo hi : ℚ) (bs : List (List RootAtom × α)) (r : Run α) :
    r ∈ guardPieces lo hi bs ↔ ∃ b ∈ bs, r ∈ clipped lo hi b.1 b.2 := by
  unfold guardPieces
  rw [(List.mergeSort_perm _ _).mem_iff]
  exact List.mem_flatMap

theorem guardPieces_length {α : Type} (lo hi : ℚ) (bs : List (List RootAtom × α)) :
    (guardPieces lo hi bs).length ≤ bs.length := by
  unfold guardPieces
  rw [List.length_mergeSort]
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have h := clipped_length lo hi b.1 b.2
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem guardPieces_bounds {α : Type} (lo hi : ℚ) (bs : List (List RootAtom × α))
    (r : Run α) (hr : r ∈ guardPieces lo hi bs) :
    lo ≤ r.lower ∧ r.lower < r.upper ∧ r.upper ≤ hi := by
  obtain ⟨b,hb,hr⟩ := (guardPieces_mem lo hi bs r).mp hr
  have h := clipped_mem lo hi b.1 b.2 r hr
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem guardPieces_partition {α : Type} (lo hi : ℚ) (bs : List (List RootAtom × α))
    (hd : bs.Pairwise (fun b c => b.2 ≠ c.2))
    (hc : ∀ x : ℝ, x ∈ Ioo (lo : ℝ) (hi : ℝ) → ∃ b ∈ bs, rootGuard b.1 x)
    (hu : ∀ b ∈ bs, ∀ c ∈ bs, ∀ x : ℝ, rootGuard b.1 x → rootGuard c.1 x → b.2 = c.2) :
    Run.Partition lo hi (guardPieces lo hi bs) := by
  have hdist : (guardPieces lo hi bs).Pairwise (fun r s => r.value ≠ s.value) := by
    unfold guardPieces
    apply List.Perm.pairwise (List.mergeSort_perm _ _).symm
    · apply List.pairwise_flatMap.mpr
      refine ⟨fun b _ => clipped_distinct lo hi b.1 b.2,?_⟩
      apply List.Pairwise.imp_of_mem ?_ hd
      intro b c hb hc hbc r hr s hs
      rw [(clipped_mem lo hi b.1 b.2 r hr).2.2.2,(clipped_mem lo hi c.1 c.2 s hs).2.2.2]
      exact hbc
    · intro r s h
      exact h.symm
  refine ⟨?_,guardPieces_bounds lo hi bs,?_⟩
  · apply Run.ordered_of_sorted_distinct _ (Run.lower_sorted _) hdist
      (fun r hr => (guardPieces_bounds lo hi bs r hr).2.1)
    intro r hr s hs x hrx hsx
    obtain ⟨b,hb,hr⟩ := (guardPieces_mem lo hi bs r).mp hr
    obtain ⟨c,hc,hs⟩ := (guardPieces_mem lo hi bs s).mp hs
    rw [(clipped_mem lo hi b.1 b.2 r hr).2.2.2,(clipped_mem lo hi c.1 c.2 s hs).2.2.2]
    exact hu b hb c hc x (clipped_active_sound lo hi b.1 b.2 r hr x hrx).2
      (clipped_active_sound lo hi c.1 c.2 s hs x hsx).2
  · have hall := Run.eventually_all_mem bs
      (fun b x => (∃ r ∈ clipped lo hi b.1 b.2, r.Active x ∧ r.value = b.2) ↔
        x ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard b.1 x)
      (fun b _ => clipped_active_ae lo hi b.1 b.2)
    filter_upwards [hall] with x hall hx
    obtain ⟨b,hb,hg⟩ := hc x hx
    obtain ⟨r,hr,hax,_⟩ := (hall b hb).mpr ⟨hx,hg⟩
    exact ⟨r,(guardPieces_mem lo hi bs r).mpr ⟨b,hb,hr⟩,hax⟩

def compareAtom (a b : Form) (strict : Bool) : RootAtom :=
  ⟨b.v-a.v,b.u-a.u,strict⟩

theorem compareAtom_holds (a b : Form) (strict : Bool) (x : ℝ) :
    (compareAtom a b strict).holds x ↔
      if strict then formValue a x < formValue b x else formValue a x ≤ formValue b x := by
  cases strict <;> simp only [compareAtom,RootAtom.holds,formValue,Rat.cast_sub,
    Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> intro h <;> linarith

def clampGuards (l u z : Form) : List (List RootAtom × ℕ) :=
  [([compareAtom z l false],0),
   ([compareAtom l z true,compareAtom z u true],1),
   ([compareAtom l z true,compareAtom u z false],2)]

theorem clampGuards_distinct (l u z : Form) :
    (clampGuards l u z).Pairwise (fun b c => b.2 ≠ c.2) := by
  simp [clampGuards]

theorem clampGuards_cover (l u z : Form) (x : ℝ) :
    ∃ b ∈ clampGuards l u z, rootGuard b.1 x := by
  by_cases hl : formValue z x ≤ formValue l x
  · exact ⟨([compareAtom z l false],0),by simp [clampGuards],
      by simpa [rootGuard,compareAtom_holds] using hl⟩
  · have hl' : formValue l x < formValue z x := lt_of_not_ge hl
    by_cases hu : formValue z x < formValue u x
    · exact ⟨([compareAtom l z true,compareAtom z u true],1),by simp [clampGuards],
        by simp [rootGuard,compareAtom_holds,hl',hu]⟩
    · have hu' : formValue u x ≤ formValue z x := le_of_not_gt hu
      exact ⟨([compareAtom l z true,compareAtom u z false],2),by simp [clampGuards],
        by simp [rootGuard,compareAtom_holds,hl',hu']⟩

theorem clampGuards_unique (l u z : Form) :
    ∀ b ∈ clampGuards l u z, ∀ c ∈ clampGuards l u z, ∀ x : ℝ,
      rootGuard b.1 x → rootGuard c.1 x → b.2 = c.2 := by
  intro b hb c hc x hb' hc'
  simp only [clampGuards,List.mem_cons,List.not_mem_nil,or_false] at hb hc
  rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    simp_all [rootGuard,compareAtom_holds] <;> linarith

theorem clamp_partition (lo hi : ℚ) (l u z : Form) :
    Run.Partition lo hi (guardPieces lo hi (clampGuards l u z)) :=
  guardPieces_partition lo hi (clampGuards l u z) (clampGuards_distinct l u z)
    (fun x _ => clampGuards_cover l u z x) (clampGuards_unique l u z)

/-- The three guarded affine alternatives, mapped back from their distinct labels. -/
def clampRuns (lo hi : ℚ) (l u z : Form) : List (Run Form) :=
  (guardPieces lo hi (clampGuards l u z)).map
    (Run.map fun k => if k = 0 then l else if k = 1 then z else u)

theorem clampRuns_length (lo hi : ℚ) (l u z : Form) :
    (clampRuns lo hi l u z).length ≤ 3 := by
  simpa only [clampRuns,List.length_map,clampGuards,List.length_cons,List.length_nil] using
    guardPieces_length lo hi (clampGuards l u z)

theorem clampRuns_partition (lo hi : ℚ) (l u z : Form) :
    Run.Partition lo hi (clampRuns lo hi l u z) :=
  Run.partition_map _ lo hi _ (clamp_partition lo hi l u z)

theorem clampRuns_sound (lo hi : ℚ) (l u z : Form)
    (ho : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), formValue l x ≤ formValue u x)
    (r : Run Form) (hr : r ∈ clampRuns lo hi l u z) (x : ℝ) (hx : r.Active x) :
    formValue r.value x = Max.max (formValue l x) (Min.min (formValue u x) (formValue z x)) := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  obtain ⟨b,hb,hp⟩ := (guardPieces_mem lo hi (clampGuards l u z) p).mp hp
  have hv := (clipped_mem lo hi b.1 b.2 p hp).2.2.2
  have hs := clipped_active_sound lo hi b.1 b.2 p hp x hx
  have ho := ho x hs.1
  simp only [clampGuards,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hl : formValue z x ≤ formValue l x := by
      simpa [rootGuard,compareAtom_holds] using hs.2
    simp only [Run.map,hv,ite_true]
    rw [max_eq_left ((min_le_right _ _).trans hl)]
  · have hh : formValue l x < formValue z x ∧ formValue z x < formValue u x := by
      simpa [rootGuard,compareAtom_holds] using hs.2
    simp only [Run.map,hv,show ¬(1 : ℕ) = 0 from by decide,ite_false,ite_true]
    rw [min_eq_right hh.2.le,max_eq_right hh.1.le]
  · have hh : formValue l x < formValue z x ∧ formValue u x ≤ formValue z x := by
      simpa [rootGuard,compareAtom_holds] using hs.2
    simp only [Run.map,hv,show ¬(2 : ℕ) = 0 from by decide,
      show ¬(2 : ℕ) = 1 from by decide,ite_false]
    rw [min_eq_left hh.2,max_eq_right ho]

/-- An existential affine partition certificate used solely by the size proof. -/
def HasPieces (f : ℝ → ℝ) (lo hi : ℚ) (n : ℕ) : Prop :=
  ∃ rs : List (Run Form), Run.Partition lo hi rs ∧
    (∀ r ∈ rs, ∀ x : ℝ, r.Active x → formValue r.value x = f x) ∧ rs.length ≤ n

theorem HasPieces.mono {f : ℝ → ℝ} {lo hi : ℚ} {n m : ℕ}
    (h : HasPieces f lo hi n) (hn : n ≤ m) : HasPieces f lo hi m := by
  obtain ⟨rs,hp,hs,hl⟩ := h
  exact ⟨rs,hp,hs,hl.trans hn⟩

theorem HasPieces.congr {f g : ℝ → ℝ} {lo hi : ℚ} {n : ℕ}
    (h : HasPieces f lo hi n) (he : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), f x = g x) :
    HasPieces g lo hi n := by
  obtain ⟨rs,hp,hs,hl⟩ := h
  exact ⟨rs,hp,fun r hr x hx => (hs r hr x hx).trans (he x (hp.active r hr x hx)),hl⟩

theorem affine_hasPieces (a : Form) (lo hi : ℚ) : HasPieces (formValue a) lo hi 1 := by
  refine ⟨single lo hi a,single_partition lo hi a,?_,?_⟩
  · intro r hr x hx
    rw [single_value lo hi a r hr]
  · unfold single
    split <;> simp

theorem HasPieces.scale {f : ℝ → ℝ} {lo hi : ℚ} {n : ℕ}
    (h : HasPieces f lo hi n) (c : ℚ) : HasPieces (fun x => (c : ℝ)*f x) lo hi n := by
  obtain ⟨rs,hp,hs,hl⟩ := h
  refine ⟨rs.map (Run.map (scaleForm c)),Run.partition_map _ lo hi rs hp,?_,?_⟩
  · intro r hr x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact (formValue_scale c p.value x).trans (congrArg (fun z : ℝ => (c : ℝ)*z) (hs p hp x hx))
  · simpa only [List.length_map] using hl

theorem HasPieces.add {f g : ℝ → ℝ} {lo hi : ℚ} {n m : ℕ}
    (hf : HasPieces f lo hi n) (hg : HasPieces g lo hi m) :
    HasPieces (fun x => f x+g x) lo hi (n+m) := by
  obtain ⟨as,ha,sa,la⟩ := hf
  obtain ⟨bs,hb,sb,lb⟩ := hg
  refine ⟨Run.overlay addForms as bs,Run.partition_overlay addForms lo hi as bs ha hb,?_,
    (Run.overlay_length addForms as bs).trans (Nat.add_le_add la lb)⟩
  intro r hr x hx
  obtain ⟨a,ha',b,hb',hr⟩ := Run.overlay_sound addForms as bs r hr
  have hv := Run.overlap_active addForms a b r hr x hx
  rw [hv.2.2,formValue_add,sa a ha' x hv.1,sb b hb' x hv.2.1]

theorem HasPieces.extremum {f g : ℝ → ℝ} {lo hi : ℚ} {n m : ℕ}
    (hf : HasPieces f lo hi n) (hg : HasPieces g lo hi m) (isMin : Bool) :
    HasPieces (fun x => if isMin then Min.min (f x) (g x) else Max.max (f x) (g x)) lo hi (2*(n+m)) := by
  obtain ⟨as,ha,sa,la⟩ := hf
  obtain ⟨bs,hb,sb,lb⟩ := hg
  refine ⟨extrema isMin as bs,extrema_partition isMin lo hi as bs ha hb,?_,?_⟩
  · intro r hr x hx
    exact extrema_sound isMin as bs (f x) (g x) x (fun a h => sa a h x) (fun b h => sb b h x) r hr hx
  · exact (extrema_length isMin as bs).trans
      (Nat.mul_le_mul_left 2 ((Nat.sub_le _ _).trans (Nat.add_le_add la lb)))

theorem flatMap_length_le {α β : Type} (as : List α) (f : α → List β) (n : ℕ)
    (h : ∀ a ∈ as, (f a).length ≤ n) : (as.flatMap f).length ≤ n*as.length := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem HasPieces.clamp {f l u : ℝ → ℝ} {lo hi : ℚ} {n a b : ℕ}
    (hf : HasPieces f lo hi n) (hl : HasPieces l lo hi a) (hu : HasPieces u lo hi b)
    (ho : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), l x ≤ u x) :
    HasPieces (fun x => Max.max (l x) (Min.min (u x) (f x))) lo hi (3*(n+a+b)) := by
  obtain ⟨zs,hz,sz,lz⟩ := hf
  obtain ⟨ls,hl,sl,ll⟩ := hl
  obtain ⟨us,hu,su,lu⟩ := hu
  let ps := Run.overlay Prod.mk (Run.overlay Prod.mk ls us) zs
  have hp : Run.Partition lo hi ps :=
    Run.partition_overlay Prod.mk lo hi _ _ (Run.partition_overlay Prod.mk lo hi _ _ hl hu) hz
  have hs : ∀ p ∈ ps, ∀ x : ℝ, p.Active x →
      formValue p.value.1.1 x = l x ∧ formValue p.value.1.2 x = u x ∧ formValue p.value.2 x = f x := by
    intro p hp' x hx
    obtain ⟨q,hq,z,hz',hp'⟩ := Run.overlay_sound Prod.mk _ zs p hp'
    have hv := Run.overlap_active Prod.mk q z p hp' x hx
    obtain ⟨lr,hl',ur,hu',hq⟩ := Run.overlay_sound Prod.mk ls us q hq
    have hw := Run.overlap_active Prod.mk lr ur q hq x hv.1
    rw [hv.2.2,hw.2.2]
    exact ⟨sl lr hl' x hw.1,su ur hu' x hw.2.1,sz z hz' x hv.2.1⟩
  let parts := fun p : Run ((Form × Form) × Form) =>
    clampRuns p.lower p.upper p.value.1.1 p.value.1.2 p.value.2
  refine ⟨ps.flatMap parts,Run.partition_refine lo hi ps parts hp
    (fun p _ => clampRuns_partition p.lower p.upper _ _ _),?_,?_⟩
  · intro r hr x hx
    obtain ⟨p,hp',hr⟩ := List.mem_flatMap.mp hr
    have hx' := (clampRuns_partition p.lower p.upper _ _ _).active r hr x hx
    have hval := hs p hp' x hx'
    have hord : ∀ y ∈ Ioo (p.lower : ℝ) (p.upper : ℝ),
        formValue p.value.1.1 y ≤ formValue p.value.1.2 y := by
      intro y hy
      have hv := hs p hp' y hy
      rw [hv.1,hv.2.1]
      exact ho y (hp.active p hp' y hy)
    exact (clampRuns_sound p.lower p.upper _ _ _ hord r hr x hx).trans
      (by rw [hval.1,hval.2.1,hval.2.2])
  · have hlen : ps.length ≤ n+a+b := by
      have h1 := Run.overlay_length Prod.mk ls us
      have h2 := Run.overlay_length Prod.mk (Run.overlay Prod.mk ls us) zs
      dsimp only [ps]
      omega
    exact (flatMap_length_le ps parts 3 (fun p _ => clampRuns_length p.lower p.upper _ _ _)).trans
      (Nat.mul_le_mul_left 3 hlen)

theorem Context.hasPieces (k : Context) (f : ℝ → ℝ) (lo hi : ℚ) (u v : ℕ)
    (hf : HasPieces f lo hi (u^6)) (hk : k.leaves ≤ v) (hv : 1 ≤ v)
    (hp : ∀ g : Formula, g.leaves ≤ v → HasPieces g.value lo hi (v^6)) :
    HasPieces (fun x => k.value x (f x)) lo hi (3*(u^6+3*v^6)) := by
  have hnv : 1 ≤ v^6 := by simpa using Nat.pow_le_pow_left hv 6
  have hbudget := k.normal_leaves
  have hoff : HasPieces (optionalValue k.normal.offset) lo hi (v^6) := by
    cases he : k.normal.offset with
    | none =>
      exact ((affine_hasPieces (⟨0,0⟩ : Form) lo hi).mono hnv).congr
        (fun x _ => by simp [formValue,optionalValue])
    | some g =>
      have hg : g.leaves ≤ v := by
        have h := hbudget.1.trans hk
        simpa only [he,optionalLeaves] using h
      exact hp g hg
  have hz := (hf.scale k.normal.slope).add hoff
  have he : (fun x => k.value x (f x)) =
      (fun x => k.normal.bounds.clip x ((k.normal.slope : ℝ)*f x+optionalValue k.normal.offset x)) :=
    funext (fun x => k.normal_value x (f x))
  rw [he]
  cases hb : k.normal.bounds with
  | none =>
    exact hz.mono (by omega)
  | lower l =>
    have hl : l.leaves ≤ v := by
      simpa only [hb,Bounds.leaves] using hbudget.2.trans hk
    exact ((hp l hl).extremum hz false).mono (by omega)
  | upper b =>
    have hb' : b.leaves ≤ v := by
      simpa only [hb,Bounds.leaves] using hbudget.2.trans hk
    exact ((hp b hb').extremum hz true).mono (by omega)
  | both l b =>
    have hmax : Max.max l.leaves b.leaves ≤ v := by
      simpa only [hb,Bounds.leaves] using hbudget.2.trans hk
    have hord : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), l.value x ≤ b.value x := by
      intro x _
      simpa only [hb,Bounds.Ordered] using k.normal_ordered x
    have hc := hz.clamp (hp l ((le_max_left _ _).trans hmax))
      (hp b ((le_max_right _ _).trans hmax)) hord
    convert hc using 1
    · rfl
    · ring

theorem formula_hasPieces_le (m : ℕ) (f : Formula) (lo hi : ℚ) (hle : f.leaves ≤ m) :
    HasPieces f.value lo hi (m^6) := by
  induction m using Nat.strong_induction_on generalizing f with
  | ind m ih =>
    let p := f.prune
    have hpm : p.leaves ≤ m := (Formula.prune_leaves_le f).trans hle
    by_cases hlt : p.leaves < m
    · have hc := (ih p.leaves hlt p (le_refl _)).mono (Nat.pow_le_pow_left hpm 6)
      exact hc.congr (fun x _ => Formula.prune_value f x)
    · have heq : p.leaves = m := by omega
      have hpos : 0 < m := by have h := Formula.leaves_pos p; omega
      by_cases hsmall : m ≤ 1
      · have hone : p.leaves = 1 := by omega
        obtain ⟨a,ha⟩ := Formula.affine_of_one_leaf p hone
        have hm : m = 1 := by omega
        simpa only [hm,one_pow] using
          (affine_hasPieces a lo hi).congr (fun x _ => (ha x).symm.trans (Formula.prune_value f x))
      · obtain ⟨g,k,hs,hgl,hgh,hg,hk⟩ := find_balanced p (Formula.prune_nonzero f) m
          (by omega) (by omega) hpm
        let u := g.leaves
        let v := m-u
        have hu : u < m := by dsimp only [u]; omega
        have hv : v < m := by have hgpos := Formula.leaves_pos g; dsimp only [u,v]; omega
        have hvpos : 1 ≤ v := by dsimp only [v]; omega
        have hkleaf : k.leaves ≤ v := by
          have h := congrArg Formula.leaves hs
          rw [Context.plug_leaves] at h
          dsimp only [u,v]
          omega
        have hgc := ih u hu g (le_refl _)
        have hc := k.hasPieces g.value lo hi u v hgc hkleaf hvpos
          (fun q hq => ih v hv q hq)
        have hsum : u+v=m := by dsimp only [v]; omega
        have hdegree : 3*(u^6+3*v^6) ≤ m^6 := by
          rw [← hsum]
          apply balanced_sixth <;> dsimp only [u,v] at * <;> omega
        exact (hc.mono hdegree).congr (fun x _ => by
          rw [← Context.plug_value,← hs]
          exact Formula.prune_value f x)

theorem Formula.hasPieces (f : Formula) (lo hi : ℚ) :
    HasPieces f.value lo hi (f.leaves^6) := formula_hasPieces_le f.leaves f lo hi (le_refl _)

theorem form_eq_of_on_open (a b : Form) (lo hi : ℝ) (hwin : lo < hi)
    (h : ∀ x ∈ Ioo lo hi, formValue a x = formValue b x) : a = b := by
  let x := (2*lo+hi)/3
  let y := (lo+2*hi)/3
  have hx : x ∈ Ioo lo hi := by dsimp only [x]; constructor <;> linarith
  have hy : y ∈ Ioo lo hi := by dsimp only [y]; constructor <;> linarith
  have hxy : x ≠ y := by dsimp only [x,y]; linarith
  have ha := h x hx
  have hb := h y hy
  unfold formValue at ha hb
  have hvR : (a.v : ℝ) = (b.v : ℝ) := by
    by_contra hv
    exact hxy (crossing_unique a b (by exact_mod_cast hv) x y ha hb)
  have huR : (a.u : ℝ) = (b.u : ℝ) := by
    rw [hvR] at ha
    exact add_right_cancel ha
  have hv : a.v = b.v := by exact_mod_cast hvR
  have hu : a.u = b.u := by exact_mod_cast huR
  cases a
  cases b
  simp_all

theorem form_eq_of_closed_overlap (a b : Run Form) (x : ℝ)
    (hb : b.lower < b.upper) (ha : a.Active x)
    (hx : (b.lower : ℝ) ≤ x ∧ x ≤ (b.upper : ℝ))
    (he : ∀ y : ℝ, a.Active y → b.Active y → formValue a.value y = formValue b.value y) :
    a.value = b.value := by
  let lo := Max.max (a.lower : ℝ) (b.lower : ℝ)
  let hi := Min.min (a.upper : ℝ) (b.upper : ℝ)
  have hw : lo < hi := by
    dsimp only [lo,hi]
    exact lt_min
      (max_lt_iff.mpr ⟨ha.1.trans ha.2,hx.1.trans_lt ha.2⟩)
      (max_lt_iff.mpr ⟨ha.1.trans_le hx.2,by exact_mod_cast hb⟩)
  apply form_eq_of_on_open a.value b.value lo hi hw
  intro y hy
  exact he y
    ⟨(le_max_left _ _).trans_lt hy.1,hy.2.trans_le (min_le_left _ _)⟩
    ⟨(le_max_right _ _).trans_lt hy.1,hy.2.trans_le (min_le_right _ _)⟩

/-- A small common affine partition covers every possible new crossing, including
crossings situated at an artificial endpoint of the witnessing partition. -/
theorem HasPieces.crossing_cover {f g : ℝ → ℝ} {lo hi : ℚ} {n m : ℕ}
    (hf : HasPieces f lo hi n) (hg : HasPieces g lo hi m) :
    ∃ cs : List ℚ, cs.length ≤ n+m-1 ∧
      ∀ a b : Run Form, ∀ c : ℚ, (c : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ) →
        a.Active (c : ℝ) → b.Active (c : ℝ) →
        (∀ y : ℝ, a.Active y → formValue a.value y = f y) →
        (∀ y : ℝ, b.Active y → formValue b.value y = g y) →
        crossing a.value b.value = some c → c ∈ cs := by
  obtain ⟨as,ha,sa,la⟩ := hf
  obtain ⟨bs,hb,sb,lb⟩ := hg
  let ps := Run.overlay Prod.mk as bs
  have hp : Run.Partition lo hi ps := Run.partition_overlay Prod.mk lo hi as bs ha hb
  have hs : ∀ p ∈ ps, ∀ y : ℝ, p.Active y →
      formValue p.value.1 y = f y ∧ formValue p.value.2 y = g y := by
    intro p hp' y hy
    obtain ⟨a,ha',b,hb',hp'⟩ := Run.overlay_sound Prod.mk as bs p hp'
    have hv := Run.overlap_active Prod.mk a b p hp' y hy
    rw [hv.2.2]
    exact ⟨sa a ha' y hv.1,sb b hb' y hv.2.1⟩
  refine ⟨ps.filterMap (fun p => crossing p.value.1 p.value.2),?_,?_⟩
  · exact (List.length_filterMap_le _ _).trans
      ((Run.overlay_length_sub_one Prod.mk as bs).trans (Nat.sub_le_sub_right (Nat.add_le_add la lb) 1))
  · intro a b c hc hac hbc hsa hsb hcross
    obtain ⟨p,hp',hpc⟩ := hp.covers_closed (c : ℝ) hc
    have hw := (hp.bounds p hp').2.1
    have heA : a.value = p.value.1 :=
      form_eq_of_closed_overlap a (Run.map Prod.fst p) (c : ℝ) hw hac hpc
        (fun y hay hpy => (hsa y hay).trans (hs p hp' y hpy).1.symm)
    have heB : b.value = p.value.2 :=
      form_eq_of_closed_overlap b (Run.map Prod.snd p) (c : ℝ) hw hbc hpc
        (fun y hby hpy => (hsb y hby).trans (hs p hp' y hpy).2.symm)
    apply List.mem_filterMap.mpr
    exact ⟨p,hp',by simpa only [← heA,← heB] using hcross⟩

/-- A crossing cover needs semantic agreement only inside its own component. -/
def CrossingCover (f g : ℝ → ℝ) (lo hi : ℚ) (cs : List ℚ) : Prop :=
  ∀ a b : Run Form, ∀ c : ℚ, (c : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ) →
    a.Active (c : ℝ) → b.Active (c : ℝ) →
    (∀ y ∈ Ioo (lo : ℝ) (hi : ℝ), a.Active y → formValue a.value y = f y) →
    (∀ y ∈ Ioo (lo : ℝ) (hi : ℝ), b.Active y → formValue b.value y = g y) →
    crossing a.value b.value = some c → c ∈ cs

theorem CrossingCover.mono {f g : ℝ → ℝ} {lo hi : ℚ} {cs ds : List ℚ}
    (h : CrossingCover f g lo hi cs) (hm : cs ⊆ ds) : CrossingCover f g lo hi ds := by
  intro a b c hc ha hb hsa hsb hr
  exact hm (h a b c hc ha hb hsa hsb hr)

theorem HasPieces.crossing_cover_on {f g : ℝ → ℝ} {lo hi : ℚ} {n m : ℕ}
    (hf : HasPieces f lo hi n) (hg : HasPieces g lo hi m) :
    ∃ cs : List ℚ, cs.length ≤ n+m-1 ∧ CrossingCover f g lo hi cs := by
  obtain ⟨cs,hlen,hcover⟩ := hf.crossing_cover hg
  refine ⟨cs,hlen,?_⟩
  intro a b c hc ha hb hsa hsb hr
  let a' : Run Form := ⟨Max.max lo a.lower,Min.min hi a.upper,a.value⟩
  let b' : Run Form := ⟨Max.max lo b.lower,Min.min hi b.upper,b.value⟩
  have hca : a'.Active (c : ℝ) := by
    simpa only [a',Run.Active,Rat.cast_max,Rat.cast_min] using
      And.intro (max_lt_iff.mpr ⟨hc.1,ha.1⟩) (lt_min hc.2 ha.2)
  have hcb : b'.Active (c : ℝ) := by
    simpa only [b',Run.Active,Rat.cast_max,Rat.cast_min] using
      And.intro (max_lt_iff.mpr ⟨hc.1,hb.1⟩) (lt_min hc.2 hb.2)
  apply hcover a' b' c hc hca hcb
  · intro y hy
    have hy' : Max.max (lo : ℝ) (a.lower : ℝ) < y ∧ y < Min.min (hi : ℝ) (a.upper : ℝ) := by
      simpa only [a',Run.Active,Rat.cast_max,Rat.cast_min] using hy
    exact hsa y ⟨(le_max_left _ _).trans_lt hy'.1,hy'.2.trans_le (min_le_left _ _)⟩
      ⟨(le_max_right _ _).trans_lt hy'.1,hy'.2.trans_le (min_le_right _ _)⟩
  · intro y hy
    have hy' : Max.max (lo : ℝ) (b.lower : ℝ) < y ∧ y < Min.min (hi : ℝ) (b.upper : ℝ) := by
      simpa only [b',Run.Active,Rat.cast_max,Rat.cast_min] using hy
    exact hsb y ⟨(le_max_left _ _).trans_lt hy'.1,hy'.2.trans_le (min_le_left _ _)⟩
      ⟨(le_max_right _ _).trans_lt hy'.1,hy'.2.trans_le (min_le_right _ _)⟩
  · exact hr

def Formula.nodeCount : Formula → ℕ
  | .affine _ => 0
  | .scale _ f => f.nodeCount
  | .binary _ f g => 1+f.nodeCount+g.nodeCount

theorem Formula.nodeCount_add_one (f : Formula) : f.nodeCount+1 = f.leaves := by
  induction f <;> simp only [nodeCount,leaves] at * <;> omega

theorem Formula.nodeCount_le (f : Formula) : f.nodeCount ≤ f.leaves := by
  have h := f.nodeCount_add_one
  omega

/-- Covers all binary nodes; additive nodes are harmless extra charges. -/
def Formula.RootsCovered (lo hi : ℚ) (cs : List ℚ) : Formula → Prop
  | .affine _ => True
  | .scale _ f => f.RootsCovered lo hi cs
  | .binary _ f g => f.RootsCovered lo hi cs ∧ g.RootsCovered lo hi cs ∧
      CrossingCover f.value g.value lo hi cs

theorem Formula.RootsCovered.mono {lo hi : ℚ} {cs ds : List ℚ} (f : Formula)
    (h : f.RootsCovered lo hi cs) (hm : cs ⊆ ds) : f.RootsCovered lo hi ds := by
  induction f with
  | affine a => trivial
  | scale c f ih => exact ih h
  | binary op f g ihf ihg => exact ⟨ihf h.1,ihg h.2.1,h.2.2.mono hm⟩

theorem pow_six_add_le (a b : ℕ) : a^6+b^6 ≤ (a+b)^6 := by
  have ha := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.le_add_right a b) 5)
  have hb := Nat.mul_le_mul_left b (Nat.pow_le_pow_left (Nat.le_add_left b a) 5)
  convert Nat.add_le_add ha hb using 1 <;> ring

theorem Formula.rootsCovered_le (f : Formula) (lo hi : ℚ) (M : ℕ) (hf : f.leaves ≤ M) :
    ∃ cs : List ℚ, f.RootsCovered lo hi cs ∧ cs.length ≤ f.nodeCount*M^6 := by
  induction f with
  | affine a => exact ⟨[],trivial,by simp [nodeCount]⟩
  | scale c f ih => exact ih hf
  | binary op f g ihf ihg =>
    have hleaf : f.leaves+g.leaves ≤ M := hf
    obtain ⟨as,ha,la⟩ := ihf (by omega)
    obtain ⟨bs,hb,lb⟩ := ihg (by omega)
    obtain ⟨cs,lc,hc⟩ := (f.hasPieces lo hi).crossing_cover_on (g.hasPieces lo hi)
    have lc' : cs.length ≤ M^6 := lc.trans ((Nat.sub_le _ _).trans
      ((pow_six_add_le f.leaves g.leaves).trans (Nat.pow_le_pow_left hleaf 6)))
    refine ⟨as++bs++cs,?_,?_⟩
    · exact ⟨Formula.RootsCovered.mono f ha (fun c hm => List.mem_append_left _ (List.mem_append_left _ hm)),
        Formula.RootsCovered.mono g hb (fun c hm => List.mem_append_left _ (List.mem_append_right _ hm)),
        hc.mono (fun c hm => List.mem_append_right _ hm)⟩
    · simp only [List.length_append,nodeCount,Nat.add_mul,Nat.one_mul]
      omega

theorem Formula.rootsCovered (f : Formula) (lo hi : ℚ) :
    ∃ cs : List ℚ, f.RootsCovered lo hi cs ∧ cs.length ≤ f.leaves^7 := by
  obtain ⟨cs,hc,hl⟩ := f.rootsCovered_le lo hi f.leaves (le_refl _)
  refine ⟨cs,hc,hl.trans ?_⟩
  convert Nat.mul_le_mul_right (f.leaves^6) f.nodeCount_le using 1 <;> ring

#print axioms Formula.rootsCovered
#print axioms HasPieces.crossing_cover
#print axioms form_eq_of_on_open
#print axioms Formula.hasPieces
#print axioms HasPieces.clamp
#print axioms clampRuns_sound
#print axioms clampRuns_length
#print axioms clamp_partition
#print axioms guardPieces_partition

end CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile.PieceBound
