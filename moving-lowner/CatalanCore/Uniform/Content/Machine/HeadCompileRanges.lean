module

public import CatalanCore.Uniform.Content.Machine.HeadBound
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile

/-- One live open range, carrying a value frozen on that range. -/
structure Run (α : Type) where
  lower : ℚ
  upper : ℚ
  value : α

namespace Run

def map {α β : Type} (f : α → β) (a : Run α) : Run β :=
  ⟨a.lower,a.upper,f a.value⟩

/-- The overlap of two currently live ranges. No branch alternatives are multiplied. -/
def overlap {α β γ : Type} (f : α → β → γ) (a : Run α) (b : Run β) : List (Run γ) :=
  let lo := Max.max a.lower b.lower
  let hi := Min.min a.upper b.upper
  if lo < hi then [⟨lo,hi,f a.value b.value⟩] else []

theorem overlap_length {α β γ : Type} (f : α → β → γ) (a : Run α) (b : Run β) :
    (overlap f a b).length ≤ 1 := by
  dsimp only [overlap]
  split <;> simp

/-- Advance the right cursor only until the current left range ends.
The unconsumed suffix is returned to the outer structural recursion. -/
def sweepOne {α β γ : Type} (f : α → β → γ) (a : Run α) :
    List (Run β) → List (Run γ) × List (Run β)
  | [] => ([],[])
  | b::bs =>
      let here := overlap f a b
      if a.upper < b.upper then (here,b::bs)
      else if a.upper = b.upper then (here,bs)
      else
        let rest := sweepOne f a bs
        (here ++ rest.1,rest.2)

/-- Merge ordered live ranges by advancing cursors; this is structural on the left list.
`sweepOne` is structural on the right list, and consumed ranges are never revisited. -/
def overlay {α β γ : Type} (f : α → β → γ) :
    List (Run α) → List (Run β) → List (Run γ)
  | [], _ => []
  | a::as, bs =>
      let step := sweepOne f a bs
      step.1 ++ overlay f as step.2

theorem sweepOne_length {α β γ : Type} (f : α → β → γ) (a : Run α)
    (bs : List (Run β)) :
    (sweepOne f a bs).1.length + (sweepOne f a bs).2.length ≤ bs.length + 1 := by
  induction bs with
  | nil => simp [sweepOne]
  | cons b bs ih =>
    have h := overlap_length f a b
    simp only [sweepOne]
    split
    · simp only [List.length_cons]
      omega
    · split
      · simp only [List.length_cons]
        omega
      · simp only [List.length_append,List.length_cons]
        omega

theorem overlay_length {α β γ : Type} (f : α → β → γ) (as : List (Run α))
    (bs : List (Run β)) : (overlay f as bs).length ≤ as.length + bs.length := by
  induction as generalizing bs with
  | nil => simp [overlay]
  | cons a as ih =>
    have hs := sweepOne_length f a bs
    have hi := ih (sweepOne f a bs).2
    simp only [overlay,List.length_append,List.length_cons]
    omega

/-- Every right cursor returned by the sweep is still an input range. -/
theorem sweepOne_remaining_mem {α β γ : Type} (f : α → β → γ) (a : Run α)
    (bs : List (Run β)) (b : Run β) (hb : b ∈ (sweepOne f a bs).2) : b ∈ bs := by
  induction bs with
  | nil => simp [sweepOne] at hb
  | cons c cs ih =>
    simp only [sweepOne] at hb
    split at hb
    · exact hb
    · split at hb
      · exact List.mem_cons_of_mem _ hb
      · exact List.mem_cons_of_mem _ (ih hb)

/-- A sweep emits only intersections with its current left range. -/
theorem sweepOne_sound {α β γ : Type} (f : α → β → γ) (a : Run α)
    (bs : List (Run β)) (r : Run γ) (hr : r ∈ (sweepOne f a bs).1) :
    ∃ b ∈ bs, r ∈ overlap f a b := by
  induction bs with
  | nil => simp [sweepOne] at hr
  | cons b bs ih =>
    simp only [sweepOne] at hr
    split at hr
    · exact ⟨b,List.mem_cons_self,hr⟩
    · split at hr
      · exact ⟨b,List.mem_cons_self,hr⟩
      · rcases List.mem_append.mp hr with hr | hr
        · exact ⟨b,List.mem_cons_self,hr⟩
        · obtain ⟨c,hc,hr⟩ := ih hr
          exact ⟨c,List.mem_cons_of_mem _ hc,hr⟩

/-- The merge emits genuine input overlaps; no unrelated pair is introduced. -/
theorem overlay_sound {α β γ : Type} (f : α → β → γ) (as : List (Run α))
    (bs : List (Run β)) (r : Run γ) (hr : r ∈ overlay f as bs) :
    ∃ a ∈ as, ∃ b ∈ bs, r ∈ overlap f a b := by
  induction as generalizing bs with
  | nil => simp [overlay] at hr
  | cons a as ih =>
    simp only [overlay] at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨b,hb,hr⟩ := sweepOne_sound f a bs r hr
      exact ⟨a,List.mem_cons_self,b,hb,hr⟩
    · obtain ⟨c,hc,b,hb,hr⟩ := ih _ hr
      exact ⟨c,List.mem_cons_of_mem _ hc,b,sweepOne_remaining_mem f a bs b hb,hr⟩

def Active {α : Type} (a : Run α) (x : ℝ) : Prop :=
  (a.lower : ℝ) < x ∧ x < (a.upper : ℝ)

theorem overlap_mem_iff {α β γ : Type} (f : α → β → γ) (a : Run α) (b : Run β)
    (r : Run γ) : r ∈ overlap f a b ↔
      Max.max a.lower b.lower < Min.min a.upper b.upper ∧
      r = ⟨Max.max a.lower b.lower,Min.min a.upper b.upper,f a.value b.value⟩ := by
  dsimp only [overlap]
  split <;> simp_all

theorem overlap_active {α β γ : Type} (f : α → β → γ) (a : Run α) (b : Run β)
    (r : Run γ) (hr : r ∈ overlap f a b) (x : ℝ) (hx : r.Active x) :
    a.Active x ∧ b.Active x ∧ r.value = f a.value b.value := by
  obtain ⟨_,rfl⟩ := (overlap_mem_iff f a b r).mp hr
  simp only [Active,Rat.cast_max,Rat.cast_min,max_lt_iff,lt_min_iff] at hx
  exact ⟨⟨hx.1.1,hx.2.1⟩,⟨hx.1.2,hx.2.2⟩,rfl⟩


/-- Ranges are ordered with disjoint interiors. -/
def Ordered {α : Type} (rs : List (Run α)) : Prop :=
  rs.Pairwise (fun a b => a.upper ≤ b.lower)

theorem overlap_exists {α β γ : Type} (f : α → β → γ) (a : Run α) (b : Run β)
    (x : ℝ) (ha : a.Active x) (hb : b.Active x) :
    ∃ r ∈ overlap f a b, r.Active x ∧ r.value = f a.value b.value := by
  have hlo : ((Max.max a.lower b.lower : ℚ) : ℝ) < x := by
    simpa only [Rat.cast_max,max_lt_iff] using And.intro ha.1 hb.1
  have hhi : x < ((Min.min a.upper b.upper : ℚ) : ℝ) := by
    simpa only [Rat.cast_min,lt_min_iff] using And.intro ha.2 hb.2
  have h : Max.max a.lower b.lower < Min.min a.upper b.upper := by
    exact_mod_cast hlo.trans hhi
  refine ⟨⟨Max.max a.lower b.lower,Min.min a.upper b.upper,f a.value b.value⟩,?_,?_,rfl⟩
  · exact (overlap_mem_iff f a b _).mpr ⟨h,rfl⟩
  · exact ⟨hlo,hhi⟩

theorem sweepOne_remaining_ordered {α β γ : Type} (f : α → β → γ) (a : Run α)
    (bs : List (Run β)) (hs : Ordered bs) : Ordered (sweepOne f a bs).2 := by
  induction bs with
  | nil => simpa [sweepOne] using hs
  | cons b bs ih =>
    have ht := (List.pairwise_cons.mp hs).2
    simp only [sweepOne]
    split
    · exact hs
    · split
      · exact ht
      · exact ih ht

/-- A right range containing a point beyond the current left endpoint cannot
be consumed by the sweep. This is the cursor invariant used by `overlay_complete`. -/
theorem sweepOne_preserves_active {α β γ : Type} (f : α → β → γ) (a : Run α)
    (bs : List (Run β)) (b : Run β) (hb : b ∈ bs) (x : ℝ) (hx : b.Active x)
    (ha : (a.upper : ℝ) ≤ x) : b ∈ (sweepOne f a bs).2 := by
  induction bs with
  | nil => simp at hb
  | cons c cs ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · have hlt : a.upper < b.upper := by exact_mod_cast ha.trans_lt hx.2
      simp only [sweepOne,if_pos hlt]
      exact List.mem_cons_self
    · simp only [sweepOne]
      split
      · exact List.mem_cons_of_mem _ hb
      · split
        · exact hb
        · exact ih hb

theorem sweepOne_complete {α β γ : Type} (f : α → β → γ) (a : Run α)
    (bs : List (Run β)) (hs : Ordered bs) (b : Run β) (hb : b ∈ bs)
    (x : ℝ) (ha : a.Active x) (hbx : b.Active x) :
    ∃ r ∈ (sweepOne f a bs).1, r.Active x ∧ r.value = f a.value b.value := by
  induction bs with
  | nil => simp at hb
  | cons c cs ih =>
    have hc := (List.pairwise_cons.mp hs).1
    have ht := (List.pairwise_cons.mp hs).2
    rcases List.mem_cons.mp hb with rfl | hb
    · obtain ⟨r,hr,hx,hv⟩ := overlap_exists f a b x ha hbx
      refine ⟨r,?_,hx,hv⟩
      simp only [sweepOne]
      split
      · exact hr
      · split
        · exact hr
        · exact List.mem_append_left _ hr
    · have hcl : (c.upper : ℝ) ≤ b.lower := by exact_mod_cast hc b hb
      have hlt : c.upper < a.upper := by exact_mod_cast (hcl.trans_lt hbx.1).trans ha.2
      have hnot : ¬ a.upper < c.upper := not_lt_of_ge hlt.le
      have hne : a.upper ≠ c.upper := ne_of_gt hlt
      obtain ⟨r,hr,hx,hv⟩ := ih ht hb
      refine ⟨r,?_,hx,hv⟩
      simp only [sweepOne,if_neg hnot,if_neg hne]
      exact List.mem_append_right _ hr

/-- Every overlap of ordered inputs is reached by the cursor merge. Together with
`overlay_sound`, this proves that branch alternatives are aligned without loss. -/
theorem overlay_complete {α β γ : Type} (f : α → β → γ) (as : List (Run α))
    (bs : List (Run β)) (has : Ordered as) (hbs : Ordered bs)
    (a : Run α) (ha : a ∈ as) (b : Run β) (hb : b ∈ bs)
    (x : ℝ) (hax : a.Active x) (hbx : b.Active x) :
    ∃ r ∈ overlay f as bs, r.Active x ∧ r.value = f a.value b.value := by
  induction as generalizing bs with
  | nil => simp at ha
  | cons c cs ih =>
    have hc := (List.pairwise_cons.mp has).1
    have ht := (List.pairwise_cons.mp has).2
    rcases List.mem_cons.mp ha with rfl | ha
    · obtain ⟨r,hr,hx,hv⟩ := sweepOne_complete f a bs hbs b hb x hax hbx
      exact ⟨r,List.mem_append_left _ hr,hx,hv⟩
    · have hcl : (c.upper : ℝ) ≤ a.lower := by exact_mod_cast hc a ha
      have hb' := sweepOne_preserves_active f c bs b hb x hbx (hcl.trans hax.1.le)
      obtain ⟨r,hr,hx,hv⟩ := ih _ ht (sweepOne_remaining_ordered f c bs hbs) ha hb'
      exact ⟨r,List.mem_append_right _ hr,hx,hv⟩


theorem overlap_bounds {α β γ : Type} (f : α → β → γ) (a : Run α) (b : Run β)
    (r : Run γ) (hr : r ∈ overlap f a b) :
    a.lower ≤ r.lower ∧ r.upper ≤ a.upper ∧ b.lower ≤ r.lower ∧ r.upper ≤ b.upper := by
  obtain ⟨_,rfl⟩ := (overlap_mem_iff f a b r).mp hr
  exact ⟨le_max_left _ _,min_le_left _ _,le_max_right _ _,min_le_right _ _⟩

theorem overlap_ordered {α β γ : Type} (f : α → β → γ) (a : Run α) (b : Run β) :
    Ordered (overlap f a b) := by
  dsimp only [overlap]
  split <;> simp [Ordered]

theorem sweepOne_ordered {α β γ : Type} (f : α → β → γ) (a : Run α)
    (bs : List (Run β)) (hs : Ordered bs) : Ordered (sweepOne f a bs).1 := by
  induction bs with
  | nil => simp [sweepOne,Ordered]
  | cons b bs ih =>
    have hc := (List.pairwise_cons.mp hs).1
    have ht := (List.pairwise_cons.mp hs).2
    simp only [sweepOne]
    split
    · exact overlap_ordered f a b
    · split
      · exact overlap_ordered f a b
      · apply List.pairwise_append.mpr
        refine ⟨overlap_ordered f a b,ih ht,?_⟩
        intro p hp q hq
        obtain ⟨c,hc',hq⟩ := sweepOne_sound f a bs q hq
        exact ((overlap_bounds f a b p hp).2.2.2).trans
          ((hc c hc').trans (overlap_bounds f a c q hq).2.2.1)

/-- The merge preserves the sorted disjoint-support invariant used by its next merge. -/
theorem overlay_ordered {α β γ : Type} (f : α → β → γ) (as : List (Run α))
    (bs : List (Run β)) (has : Ordered as) (hbs : Ordered bs) : Ordered (overlay f as bs) := by
  induction as generalizing bs with
  | nil => simp [overlay,Ordered]
  | cons a as ih =>
    have hc := (List.pairwise_cons.mp has).1
    have ht := (List.pairwise_cons.mp has).2
    simp only [overlay]
    apply List.pairwise_append.mpr
    refine ⟨sweepOne_ordered f a bs hbs,ih _ ht (sweepOne_remaining_ordered f a bs hbs),?_⟩
    intro p hp q hq
    obtain ⟨b,hb,hp⟩ := sweepOne_sound f a bs p hp
    obtain ⟨c,hc',d,hd,hq⟩ := overlay_sound f as (sweepOne f a bs).2 q hq
    exact ((overlap_bounds f a b p hp).2.1).trans
      ((hc c hc').trans (overlap_bounds f c d q hq).1)


open MeasureTheory Set Filter

/-- A finite ordered partition of a fixed window, with coverage away from seams. -/
structure Partition {α : Type} (lo hi : ℚ) (rs : List (Run α)) : Prop where
  ordered : Ordered rs
  bounds : ∀ r ∈ rs, lo ≤ r.lower ∧ r.lower < r.upper ∧ r.upper ≤ hi
  covers : ∀ᵐ x : ℝ, x ∈ Ioo (lo : ℝ) (hi : ℝ) → ∃ r ∈ rs, r.Active x

theorem partition_map {α β : Type} (f : α → β) (lo hi : ℚ) (rs : List (Run α))
    (h : Partition lo hi rs) : Partition lo hi (rs.map (Run.map f)) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Ordered,List.pairwise_map,Run.map] using h.ordered
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact h.bounds a ha
  · filter_upwards [h.covers] with x hx hw
    obtain ⟨r,hr,hx⟩ := hx hw
    exact ⟨Run.map f r,List.mem_map.mpr ⟨r,hr,rfl⟩,hx⟩

theorem partition_overlay {α β γ : Type} (f : α → β → γ) (lo hi : ℚ)
    (as : List (Run α)) (bs : List (Run β)) (ha : Partition lo hi as)
    (hb : Partition lo hi bs) : Partition lo hi (overlay f as bs) := by
  refine ⟨overlay_ordered f as bs ha.ordered hb.ordered,?_,?_⟩
  · intro r hr
    obtain ⟨a,ha',b,hb',hr⟩ := overlay_sound f as bs r hr
    have hbounds := overlap_bounds f a b r hr
    have hlive : r.lower < r.upper := by
      obtain ⟨hw,rfl⟩ := (overlap_mem_iff f a b r).mp hr
      exact hw
    exact ⟨(ha.bounds a ha').1.trans hbounds.1,hlive,
      hbounds.2.1.trans (ha.bounds a ha').2.2⟩
  · filter_upwards [ha.covers,hb.covers] with x hax hbx hw
    obtain ⟨a,ha',hax⟩ := hax hw
    obtain ⟨b,hb',hbx⟩ := hbx hw
    obtain ⟨r,hr,hx,_⟩ := overlay_complete f as bs ha.ordered hb.ordered a ha' b hb' x hax hbx
    exact ⟨r,hr,hx⟩


theorem lower_sorted {α : Type} (rs : List (Run α)) :
    (rs.mergeSort (fun r s => decide (r.lower ≤ s.lower))).Pairwise
      (fun r s => r.lower ≤ s.lower) := by
  refine List.Pairwise.imp (R := fun r s : Run α => decide (r.lower ≤ s.lower) = true)
    (fun h => of_decide_eq_true h) ?_
  exact List.pairwise_mergeSort
    (by intro r s t; simp only [decide_eq_true_eq]; exact le_trans)
    (by intro r s; simp only [Bool.or_eq_true,decide_eq_true_eq]; exact le_total _ _) rs

theorem ordered_of_sorted_distinct {α : Type} (rs : List (Run α))
    (hl : rs.Pairwise (fun r s => r.lower ≤ s.lower))
    (hd : rs.Pairwise (fun r s => r.value ≠ s.value))
    (hb : ∀ r ∈ rs, r.lower < r.upper)
    (hv : ∀ r ∈ rs, ∀ s ∈ rs, ∀ x : ℝ, r.Active x → s.Active x → r.value = s.value) :
    Ordered rs := by
  apply List.Pairwise.imp_of_mem ?_ (hl.and hd)
  intro r s hr hs hpair
  by_contra hbad
  have hlt : (s.lower : ℝ) < Min.min (r.upper : ℝ) (s.upper : ℝ) := by
    exact lt_min (by exact_mod_cast lt_of_not_ge hbad) (by exact_mod_cast hb s hs)
  let x : ℝ := ((s.lower : ℝ)+Min.min (r.upper : ℝ) (s.upper : ℝ))/2
  have hxlo : (s.lower : ℝ) < x := by dsimp [x]; linarith only [hlt]
  have hxhi : x < Min.min (r.upper : ℝ) (s.upper : ℝ) := by dsimp [x]; linarith only [hlt]
  apply hpair.2
  exact hv r hr s hs x
    ⟨(show (r.lower : ℝ) ≤ s.lower by exact_mod_cast hpair.1).trans_lt hxlo,
      hxhi.trans_le (min_le_left _ _)⟩ ⟨hxlo,hxhi.trans_le (min_le_right _ _)⟩

theorem eventually_all_mem {α : Type} (rs : List α) (P : α → ℝ → Prop)
    (h : ∀ r ∈ rs, ∀ᵐ x : ℝ, P r x) : ∀ᵐ x : ℝ, ∀ r ∈ rs, P r x := by
  induction rs with
  | nil => exact Filter.Eventually.of_forall (by simp)
  | cons r rs ih =>
    have ht : ∀ a ∈ rs, ∀ᵐ x : ℝ, P a x := fun a ha => h a (List.mem_cons_of_mem _ ha)
    filter_upwards [h r List.mem_cons_self,ih ht] with x hr hrs
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hr
    · exact hrs a ha

/-- Replacing each live range by its own ordered partition preserves the global
partition. This handles bound-index bodies and extremum splits uniformly. -/
theorem partition_refine {α β : Type} (lo hi : ℚ) (rs : List (Run α))
    (f : Run α → List (Run β)) (h : Partition lo hi rs)
    (hf : ∀ r ∈ rs, Partition r.lower r.upper (f r)) :
    Partition lo hi (rs.flatMap f) := by
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun r hr => (hf r hr).ordered,?_⟩
    apply List.Pairwise.imp_of_mem ?_ h.ordered
    intro r s hr hs hrs a ha b hb
    exact ((hf r hr).bounds a ha).2.2.trans
      (hrs.trans ((hf s hs).bounds b hb).1)
  · intro a ha
    obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp ha
    have hb := (hf r hr).bounds a ha
    have hc := h.bounds r hr
    exact ⟨hc.1.trans hb.1,hb.2.1,hb.2.2.trans hc.2.2⟩
  · have hall := eventually_all_mem rs
      (fun r x => x ∈ Ioo (r.lower : ℝ) (r.upper : ℝ) → ∃ a ∈ f r, a.Active x)
      (fun r hr => (hf r hr).covers)
    filter_upwards [h.covers,hall] with x hx hall hw
    obtain ⟨r,hr,hx⟩ := hx hw
    obtain ⟨a,ha,hx⟩ := hall r hr hx
    exact ⟨a,List.mem_flatMap.mpr ⟨r,hr,ha⟩,hx⟩

theorem partition_fold {ι α : Type} (f : α → α → α) (lo hi : ℚ)
    (parts : ι → List (Run α)) (order : List ι) (acc : List (Run α))
    (ha : Partition lo hi acc) (hf : ∀ i ∈ order, Partition lo hi (parts i)) :
    Partition lo hi (order.foldl (fun out i => overlay f out (parts i)) acc) := by
  induction order generalizing acc with
  | nil => exact ha
  | cons i is ih =>
    exact ih _ (partition_overlay f lo hi acc (parts i) ha (hf i List.mem_cons_self))
      (fun j hj => hf j (List.mem_cons_of_mem _ hj))

theorem Partition.active {α : Type} {lo hi : ℚ} {rs : List (Run α)}
    (h : Partition lo hi rs) (r : Run α) (hr : r ∈ rs) (x : ℝ) (hx : r.Active x) :
    x ∈ Ioo (lo : ℝ) (hi : ℝ) := by
  have hb := h.bounds r hr
  exact ⟨(show (lo : ℝ) ≤ r.lower by exact_mod_cast hb.1).trans_lt hx.1,
    hx.2.trans_le (show (r.upper : ℝ) ≤ hi by exact_mod_cast hb.2.2)⟩

theorem sum_active_eq {α : Type} (rs : List (Run α)) (h : Ordered rs)
    (x : ℝ) (w : Run α → ℝ) (r : Run α) (hr : r ∈ rs) (hx : r.Active x) :
    (rs.map (fun a => by classical exact if a.Active x then w a else 0)).sum = w r := by
  classical
  induction rs generalizing r with
  | nil => simp at hr
  | cons a as ih =>
    have hc := (List.pairwise_cons.mp h).1
    have ht := (List.pairwise_cons.mp h).2
    rcases List.mem_cons.mp hr with heq | hr
    · subst r
      have hs : (as.map (fun b => if b.Active x then w b else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro v hv
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
        have hna : ¬b.Active x := by
          intro hbx
          have hab : (a.upper : ℝ) ≤ b.lower := by exact_mod_cast hc b hb
          exact not_lt_of_ge (hab.trans hbx.1.le) hx.2
        exact if_neg hna
      simp only [List.map_cons,List.sum_cons,if_pos hx,hs,add_zero]
    · have hna : ¬a.Active x := by
        intro hax
        have hab : (a.upper : ℝ) ≤ r.lower := by exact_mod_cast hc r hr
        exact not_lt_of_ge (hab.trans hx.1.le) hax.2
      simpa only [List.map_cons,List.sum_cons,if_neg hna,zero_add] using ih ht r hr hx

theorem lower_strict {α : Type} (lo hi : ℚ) (rs : List (Run α)) (h : Partition lo hi rs) :
    rs.Pairwise (fun a b => a.lower < b.lower) := by
  apply List.Pairwise.imp_of_mem ?_ h.ordered
  intro a b ha hb hab
  exact ((h.bounds a ha).2.1).trans_le hab

theorem sweepOne_length_le {α β γ : Type} (f : α → β → γ) (a : Run α)
    (bs : List (Run β)) : (sweepOne f a bs).1.length ≤ bs.length := by
  induction bs with
  | nil => simp [sweepOne]
  | cons b bs ih =>
    have h := overlap_length f a b
    simp only [sweepOne]
    split
    · simp only [List.length_cons]
      omega
    · split
      · simp only [List.length_cons]
        omega
      · simp only [List.length_append,List.length_cons]
        omega

theorem overlay_nil_right {α β γ : Type} (f : α → β → γ) (as : List (Run α)) :
    overlay f as [] = [] := by
  induction as <;> simp only [overlay,sweepOne,List.nil_append, *]

/-- A cursor path through two finite lists visits at most L+R-1 pairs.
This stronger count is valid even without order or nonempty-window hypotheses. -/
theorem overlay_length_sub_one {α β γ : Type} (f : α → β → γ) (as : List (Run α))
    (bs : List (Run β)) : (overlay f as bs).length ≤ as.length+bs.length-1 := by
  induction as generalizing bs with
  | nil => simp [overlay]
  | cons a as ih =>
    have hstep := sweepOne_length f a bs
    have hsingle := sweepOne_length_le f a bs
    by_cases ha : as = []
    · subst as
      simpa only [overlay,List.nil_append,List.length_append,List.length_nil,List.length_cons,
        Nat.zero_add,Nat.add_zero,Nat.add_sub_cancel_left] using hsingle
    · have has : 0 < as.length := by
        have hn : as.length ≠ 0 := fun hz => ha (List.length_eq_zero_iff.mp hz)
        omega
      by_cases hb : (sweepOne f a bs).2 = []
      · simp only [overlay,hb,overlay_nil_right,List.append_nil,List.length_cons]
        omega
      · have hbs : 0 < (sweepOne f a bs).2.length := by
          have hn : (sweepOne f a bs).2.length ≠ 0 := fun hz => hb (List.length_eq_zero_iff.mp hz)
          omega
        have hi := ih (sweepOne f a bs).2
        simp only [overlay,List.length_append,List.length_cons]
        omega

theorem closed_support_isClosed {α : Type} (rs : List (Run α)) :
    IsClosed {x : ℝ | ∃ r ∈ rs, x ∈ Icc (r.lower : ℝ) (r.upper : ℝ)} := by
  induction rs with
  | nil => simpa using (isClosed_empty : IsClosed (∅ : Set ℝ))
  | cons r rs ih =>
    convert (isClosed_Icc (a := (r.lower : ℝ)) (b := (r.upper : ℝ))).union ih using 1
    ext x
    simp [or_and_right,exists_or]

/-- Finite a.e. coverage gives closed-support coverage even at an artificial seam. -/
theorem Partition.covers_closed {α : Type} {lo hi : ℚ} {rs : List (Run α)}
    (h : Partition lo hi rs) (x : ℝ) (hx : x ∈ Ioo (lo : ℝ) (hi : ℝ)) :
    ∃ r ∈ rs, (r.lower : ℝ) ≤ x ∧ x ≤ (r.upper : ℝ) := by
  classical
  let C : Set ℝ := {y | ∃ r ∈ rs, y ∈ Icc (r.lower : ℝ) (r.upper : ℝ)}
  have hc : IsClosed C := closed_support_isClosed rs
  have hn : ∀ᵐ y : ℝ, ¬y ∈ Ioo (lo : ℝ) (hi : ℝ) \ C := by
    filter_upwards [h.covers] with y hy
    rintro ⟨hyi,hyc⟩
    obtain ⟨r,hr,hry⟩ := hy hyi
    exact hyc ⟨r,hr,hry.1.le,hry.2.le⟩
  have hz : volume (Ioo (lo : ℝ) (hi : ℝ) \ C) = 0 := by
    have heq : {y : ℝ | ¬¬y ∈ Ioo (lo : ℝ) (hi : ℝ) \ C} =
        Ioo (lo : ℝ) (hi : ℝ) \ C := by ext y; simp [and_assoc]
    rw [ae_iff,heq] at hn
    exact hn
  have he : Ioo (lo : ℝ) (hi : ℝ) \ C = ∅ :=
    (isOpen_Ioo.sdiff hc).eq_empty_of_measure_zero hz
  by_contra hbad
  have hxc : x ∉ C := hbad
  have : x ∈ (∅ : Set ℝ) := he ▸ ⟨hx,hxc⟩
  exact this


end Run
#print axioms Run.overlay_ordered
#print axioms Run.overlay_complete
end CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile
