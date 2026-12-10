module

public import CatalanCore.Uniform.Content.Machine.HeadCompileRanges

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile.Run
open MeasureTheory Set Filter

theorem Partition.tail {α : Type} {lo hi : ℚ} {r : Run α} {rs : List (Run α)}
    (h : Partition lo hi (r::rs)) : Partition r.upper hi rs := by
  have hh := (List.pairwise_cons.mp h.ordered).1
  have hr := h.bounds r List.mem_cons_self
  refine ⟨(List.pairwise_cons.mp h.ordered).2,?_,?_⟩
  · intro a ha
    have hb := h.bounds a (List.mem_cons_of_mem _ ha)
    exact ⟨hh a ha,hb.2⟩
  · filter_upwards [h.covers] with x hx hwin
    have hlo : (lo : ℝ) ≤ r.upper := by exact_mod_cast hr.1.trans hr.2.1.le
    obtain ⟨a,ha,hax⟩ := hx ⟨hlo.trans_lt hwin.1,hwin.2⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact False.elim ((lt_irrefl x) (hax.2.trans hwin.1))
    · exact ⟨a,ha,hax⟩

theorem Partition.nil_window {α : Type} {lo hi : ℚ} (h : Partition lo hi ([] : List (Run α))) :
    hi ≤ lo := by
  by_contra hn
  have hw : lo < hi := lt_of_not_ge hn
  let x : ℝ := ((lo : ℝ)+(hi : ℝ))/2
  have hx : x ∈ Ioo (lo : ℝ) (hi : ℝ) := by
    have hR : (lo : ℝ) < hi := by exact_mod_cast hw
    dsimp only [x]
    constructor <;> linarith
  obtain ⟨r,hr,_⟩ := h.covers_closed x hx
  simp at hr

theorem Partition.head_lower {α : Type} {lo hi : ℚ} {r : Run α} {rs : List (Run α)}
    (h : Partition lo hi (r::rs)) : r.lower = lo := by
  have hr := h.bounds r List.mem_cons_self
  apply le_antisymm ?_ hr.1
  by_contra hn
  have hw : lo < r.lower := lt_of_not_ge hn
  let x : ℝ := ((lo : ℝ)+(r.lower : ℝ))/2
  have hx : x ∈ Ioo (lo : ℝ) (r.lower : ℝ) := by
    have hR : (lo : ℝ) < r.lower := by exact_mod_cast hw
    dsimp only [x]
    constructor <;> linarith
  have hhi : (r.lower : ℝ) ≤ hi := by exact_mod_cast hr.2.1.le.trans hr.2.2
  obtain ⟨a,ha,hax⟩ := h.covers_closed x ⟨hx.1,hx.2.trans_le hhi⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact (not_lt_of_ge hax.1) hx.2
  · have hle : r.upper ≤ a.lower := (List.pairwise_cons.mp h.ordered).1 a ha
    have hR : (r.lower : ℝ) < a.lower := by exact_mod_cast hr.2.1.trans_le hle
    exact (not_lt_of_ge (hR.le.trans hax.1)) hx.2

theorem Partition.endpoints {α : Type} {lo hi : ℚ} {rs : List (Run α)}
    (h : Partition lo hi rs) (r : Run α) (hr : r ∈ rs) :
    (r.lower = lo ∨ r.lower ∈ (rs.drop 1).map (fun p => p.lower)) ∧
      (r.upper = hi ∨ r.upper ∈ (rs.drop 1).map (fun p => p.lower)) := by
  induction rs generalizing lo r with
  | nil => simp at hr
  | cons a as ih =>
    have ht := h.tail
    have ha := h.bounds a List.mem_cons_self
    have hcut : as ≠ [] → a.upper ∈ as.map (fun p => p.lower) := by
      intro hn
      cases as with
      | nil => exact False.elim (hn rfl)
      | cons b bs =>
        have hb : b.lower = a.upper := ht.head_lower
        exact List.mem_map.mpr ⟨b,List.mem_cons_self,hb⟩
    have hsub : ∀ q ∈ (as.drop 1).map (fun p => p.lower), q ∈ as.map (fun p => p.lower) := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      exact List.mem_map.mpr ⟨p,(List.drop_sublist 1 as).subset hp,rfl⟩
    simp only [List.drop_succ_cons,List.drop_zero]
    rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨Or.inl h.head_lower,?_⟩
      by_cases hn : as = []
      · have hnil : Partition r.upper hi ([] : List (Run α)) := hn ▸ ht
        exact Or.inl (le_antisymm ha.2.2 hnil.nil_window)
      · exact Or.inr (hcut hn)
    · have hn : as ≠ [] := by intro he; simp [he] at hr
      have he := ih ht r hr
      refine ⟨?_,he.2.imp_right (fun hm => hsub _ hm)⟩
      rcases he.1 with he | he
      · exact Or.inr (he ▸ hcut hn)
      · exact Or.inr (hsub _ he)

/-- A subwindow containing no recorded seam lies in one original live range. -/
theorem Partition.unbroken {α : Type} {lo hi a b : ℚ} {rs : List (Run α)}
    (h : Partition lo hi rs) (hab : a < b) (ha : lo ≤ a) (hb : b ≤ hi)
    (hc : ∀ c ∈ (rs.drop 1).map (fun p => p.lower), ¬(a < c ∧ c < b)) :
    ∃ r ∈ rs, r.lower ≤ a ∧ b ≤ r.upper := by
  let x : ℝ := ((a : ℝ)+(b : ℝ))/2
  have hx : x ∈ Ioo (a : ℝ) (b : ℝ) := by
    have hR : (a : ℝ) < b := by exact_mod_cast hab
    dsimp only [x]
    constructor <;> linarith
  have haR : (lo : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (b : ℝ) ≤ hi := by exact_mod_cast hb
  obtain ⟨r,hr,hx'⟩ := h.covers_closed x ⟨haR.trans_lt hx.1,hx.2.trans_le hbR⟩
  have he := h.endpoints r hr
  refine ⟨r,hr,?_,?_⟩
  · rcases he.1 with he | he
    · exact he ▸ ha
    · by_contra hn
      exact hc r.lower he ⟨lt_of_not_ge hn,by exact_mod_cast hx'.1.trans_lt hx.2⟩
  · rcases he.2 with he | he
    · exact he ▸ hb
    · by_contra hn
      exact hc r.upper he ⟨by exact_mod_cast hx.1.trans_le hx'.2,lt_of_not_ge hn⟩

theorem Partition.seam_neighbors {α : Type} {lo hi : ℚ} {rs : List (Run α)}
    (h : Partition lo hi rs) (hd : rs.Pairwise (fun a b => a.value ≠ b.value))
    (c : ℚ) (hc : c ∈ (rs.drop 1).map (fun p => p.lower)) :
    ∃ a ∈ rs, ∃ b ∈ rs, a.upper = c ∧ b.lower = c ∧ a.value ≠ b.value := by
  induction rs generalizing lo with
  | nil => simp at hc
  | cons a as ih =>
    cases as with
    | nil => simp at hc
    | cons b bs =>
      simp only [List.drop_succ_cons,List.drop_zero] at hc
      obtain ⟨r,hr,he⟩ := List.mem_map.mp hc
      rcases List.mem_cons.mp hr with hr | hr
      · subst r
        have hb : b.lower = a.upper := h.tail.head_lower
        exact ⟨a,List.mem_cons_self,b,List.mem_cons_of_mem _ List.mem_cons_self,
          hb.symm.trans he,he,(List.pairwise_cons.mp hd).1 b List.mem_cons_self⟩
      · have hc' : c ∈ ((b::bs).drop 1).map (fun p => p.lower) :=
          List.mem_map.mpr ⟨r,hr,he⟩
        obtain ⟨l,hl,r,hr,he⟩ := ih h.tail (List.pairwise_cons.mp hd).2 hc'
        exact ⟨l,List.mem_cons_of_mem _ hl,r,List.mem_cons_of_mem _ hr,he⟩

/-- A primitive with pairwise distinct labels cannot retain an internal endpoint
inside an interval on which all its live labels have the same value. -/
theorem Partition.no_endpoint_of_constant {α : Type} {wlo whi lo hi : ℚ} {rs : List (Run α)}
    (h : Partition wlo whi rs) (hd : rs.Pairwise (fun a b => a.value ≠ b.value))
    (k : α) (hk : ∀ r ∈ rs, ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), r.Active x → r.value = k)
    (c : ℚ) (hcw : wlo < c ∧ c < whi) (hc : lo < c ∧ c < hi)
    (r : Run α) (hr : r ∈ rs) (he : r.lower = c ∨ r.upper = c) : False := by
  have hcut : c ∈ (rs.drop 1).map (fun p => p.lower) := by
    have hep := h.endpoints r hr
    rcases he with he | he
    · rw [he] at hep
      exact hep.1.resolve_left (ne_of_gt hcw.1)
    · rw [he] at hep
      exact hep.2.resolve_left (ne_of_lt hcw.2)
  obtain ⟨a,ha,b,hb,hac,hbc,hne⟩ := h.seam_neighbors hd c hcut
  have haw := (h.bounds a ha).2.1
  have hbw := (h.bounds b hb).2.1
  have hl : Max.max (a.lower : ℝ) (lo : ℝ) < (c : ℝ) := by
    apply max_lt_iff.mpr
    exact ⟨by exact_mod_cast haw.trans_le hac.le,by exact_mod_cast hc.1⟩
  have hu : (c : ℝ) < Min.min (b.upper : ℝ) (hi : ℝ) := by
    apply lt_min
    · exact_mod_cast hbc ▸ hbw
    · exact_mod_cast hc.2
  let x := (Max.max (a.lower : ℝ) (lo : ℝ)+(c : ℝ))/2
  let y := ((c : ℝ)+Min.min (b.upper : ℝ) (hi : ℝ))/2
  have hxl : Max.max (a.lower : ℝ) (lo : ℝ) < x := by dsimp only [x]; linarith
  have hxc : x < (c : ℝ) := by dsimp only [x]; linarith
  have hyc : (c : ℝ) < y := by dsimp only [y]; linarith
  have hyu : y < Min.min (b.upper : ℝ) (hi : ℝ) := by dsimp only [y]; linarith
  have hcL : (lo : ℝ) < c := by exact_mod_cast hc.1
  have hcU : (c : ℝ) < hi := by exact_mod_cast hc.2
  apply hne
  exact (hk a ha x ⟨(le_max_right _ _).trans_lt hxl,hxc.trans hcU⟩
    ⟨(le_max_left _ _).trans_lt hxl,by simpa only [hac] using hxc⟩).trans
    (hk b hb y ⟨hcL.trans hyc,hyu.trans_le (min_le_right _ _)⟩
      ⟨by simpa only [hbc] using hyc,hyu.trans_le (min_le_left _ _)⟩).symm

def Endpoint {α : Type} (r : Run α) (c : ℚ) : Prop := r.lower = c ∨ r.upper = c

theorem overlap_endpoint {α β γ : Type} (f : α → β → γ) (a : Run α) (b : Run β)
    (r : Run γ) (hr : r ∈ overlap f a b) (c : ℚ) (hc : r.Endpoint c) :
    a.Endpoint c ∨ b.Endpoint c := by
  obtain ⟨hw,rfl⟩ := (overlap_mem_iff f a b r).mp hr
  rcases hc with hc | hc
  · by_cases hab : a.lower ≤ b.lower
    · exact Or.inr (Or.inl (by simpa only [max_eq_right hab] using hc))
    · exact Or.inl (Or.inl (by simpa only [max_eq_left (le_of_not_ge hab)] using hc))
  · by_cases hab : a.upper ≤ b.upper
    · exact Or.inl (Or.inr (by simpa only [min_eq_left hab] using hc))
    · exact Or.inr (Or.inr (by simpa only [min_eq_right (le_of_not_ge hab)] using hc))

theorem overlay_endpoint {α β γ : Type} (f : α → β → γ) (as : List (Run α)) (bs : List (Run β))
    (r : Run γ) (hr : r ∈ overlay f as bs) (c : ℚ) (hc : r.Endpoint c) :
    (∃ a ∈ as, a.Endpoint c) ∨ ∃ b ∈ bs, b.Endpoint c := by
  obtain ⟨a,ha,b,hb,hr⟩ := overlay_sound f as bs r hr
  rcases overlap_endpoint f a b r hr c hc with ha' | hb'
  · exact Or.inl ⟨a,ha,ha'⟩
  · exact Or.inr ⟨b,hb,hb'⟩

theorem fold_endpoint {ι α : Type} (f : α → α → α) (parts : ι → List (Run α))
    (order : List ι) (acc : List (Run α)) (r : Run α)
    (hr : r ∈ order.foldl (fun out i => overlay f out (parts i)) acc) (c : ℚ) (hc : r.Endpoint c) :
    (∃ a ∈ acc, a.Endpoint c) ∨ ∃ i ∈ order, ∃ b ∈ parts i, b.Endpoint c := by
  induction order generalizing acc with
  | nil => exact Or.inl ⟨r,hr,hc⟩
  | cons i is ih =>
    rcases ih (overlay f acc (parts i)) hr with hnew | htail
    · obtain ⟨a,ha,he⟩ := hnew
      rcases overlay_endpoint f acc (parts i) a ha c he with hacc | hi
      · exact Or.inl hacc
      · exact Or.inr ⟨i,List.mem_cons_self,hi⟩
    · obtain ⟨j,hj,b,hb,he⟩ := htail
      exact Or.inr ⟨j,List.mem_cons_of_mem _ hj,b,hb,he⟩

theorem Partition.endpoint_bounds {α : Type} {lo hi : ℚ} {rs : List (Run α)}
    (h : Partition lo hi rs) (r : Run α) (hr : r ∈ rs) (c : ℚ) (he : r.Endpoint c) :
    lo ≤ c ∧ c ≤ hi := by
  have hb := h.bounds r hr
  rcases he with he | he
  · rw [← he]
    exact ⟨hb.1,hb.2.1.le.trans hb.2.2⟩
  · rw [← he]
    exact ⟨hb.1.trans hb.2.1.le,hb.2.2⟩

theorem Partition.endpoint_strict {α : Type} {lo hi : ℚ} {rs : List (Run α)}
    (h : Partition lo hi rs) (r : Run α) (hr : r ∈ rs) (c : ℚ) (he : r.Endpoint c)
    (hn : ¬(lo = c ∨ hi = c)) : lo < c ∧ c < hi := by
  have hb := h.endpoint_bounds r hr c he
  exact ⟨lt_of_le_of_ne hb.1 (fun he => hn (Or.inl he)),
    lt_of_le_of_ne hb.2 (fun he => hn (Or.inr he.symm))⟩

theorem Partition.cut_bounds {α : Type} {lo hi : ℚ} {rs : List (Run α)}
    (h : Partition lo hi rs) (c : ℚ) (hc : c ∈ (rs.drop 1).map (fun p => p.lower)) :
    lo < c ∧ c < hi := by
  cases rs with
  | nil => simp at hc
  | cons a as =>
    simp only [List.drop_succ_cons,List.drop_zero] at hc
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hc
    have ha := h.bounds a List.mem_cons_self
    have hb := h.bounds r (List.mem_cons_of_mem _ hr)
    have hle := (List.pairwise_cons.mp h.ordered).1 r hr
    rw [← he,← h.head_lower]
    exact ⟨ha.2.1.trans_le hle,hb.2.1.trans_le hb.2.2⟩

/-- Proof-only refinement at one prescribed cut. -/
def splitOne {α : Type} (c : ℚ) (r : Run α) : List (Run α) :=
  if r.lower < c ∧ c < r.upper then [⟨r.lower,c,r.value⟩,⟨c,r.upper,r.value⟩] else [r]

def splitAll {α : Type} (c : ℚ) (rs : List (Run α)) : List (Run α) := rs.flatMap (splitOne c)

theorem splitOne_partition {α : Type} (c : ℚ) (r : Run α) (hw : r.lower < r.upper) :
    Partition r.lower r.upper (splitOne c r) := by
  unfold splitOne
  split
  · rename_i hc
    refine ⟨by simp [Ordered],?_,?_⟩
    · intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨le_refl _,hc.1,hc.2.le⟩
      · exact ⟨hc.1.le,hc.2,le_refl _⟩
    · filter_upwards [volume.ae_ne (c : ℝ)] with x hxc hx
      by_cases hxC : x < (c : ℝ)
      · exact ⟨⟨r.lower,c,r.value⟩,by simp,⟨hx.1,hxC⟩⟩
      · have hcX : (c : ℝ) < x := lt_of_le_of_ne (le_of_not_gt hxC) hxc.symm
        exact ⟨⟨c,r.upper,r.value⟩,by simp,⟨hcX,hx.2⟩⟩
  · refine ⟨by simp [Ordered],?_,Filter.Eventually.of_forall (fun x hx => ⟨r,by simp,hx⟩)⟩
    intro s hs
    simp only [List.mem_singleton] at hs
    subst s
    exact ⟨le_refl _,hw,le_refl _⟩

theorem splitOne_data {α : Type} (c : ℚ) (r s : Run α) (hs : s ∈ splitOne c r) :
    r.lower ≤ s.lower ∧ s.upper ≤ r.upper ∧
      (s.lower = r.lower ∨ s.lower = c) ∧ (s.upper = r.upper ∨ s.upper = c) := by
  unfold splitOne at hs
  split at hs
  · rename_i hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨le_refl _,hc.2.le,Or.inl rfl,Or.inr rfl⟩
    · exact ⟨hc.1.le,le_refl _,Or.inr rfl,Or.inl rfl⟩
  · simp only [List.mem_singleton] at hs
    subst s
    exact ⟨le_refl _,le_refl _,Or.inl rfl,Or.inl rfl⟩

theorem splitOne_no_cut {α : Type} (c : ℚ) (r s : Run α) (hs : s ∈ splitOne c r) :
    ¬(s.lower < c ∧ c < s.upper) := by
  unfold splitOne at hs
  split at hs
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> simp
  · rename_i hc
    simp only [List.mem_singleton] at hs
    subst s
    exact hc

theorem splitAll_eq {α : Type} (c : ℚ) (rs : List (Run α))
    (h : ∀ r ∈ rs, ¬(r.lower < c ∧ c < r.upper)) : splitAll c rs = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := h r List.mem_cons_self
    have ht := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simpa only [splitAll,List.flatMap_cons,splitOne,if_neg hr,List.singleton_append] using congrArg (List.cons r) ht

theorem splitAll_length {α : Type} (c : ℚ) (rs : List (Run α)) (h : Ordered rs) :
    (splitAll c rs).length ≤ rs.length+1 := by
  induction rs with
  | nil => simp [splitAll]
  | cons r rs ih =>
    by_cases hc : r.lower < c ∧ c < r.upper
    · have ht : splitAll c rs = rs := by
        apply splitAll_eq
        intro s hs hinside
        have hle := (List.pairwise_cons.mp h).1 s hs
        exact (not_lt_of_ge (hc.2.le.trans hle)) hinside.1
      simp only [splitAll,List.flatMap_cons,splitOne,if_pos hc,List.length_append,List.length_cons,List.length_nil]
      change 2+(splitAll c rs).length ≤ rs.length+1+1
      rw [ht]
      omega
    · have ht := ih (List.pairwise_cons.mp h).2
      simpa only [splitAll,List.flatMap_cons,splitOne,if_neg hc,List.singleton_append,List.length_cons] using
        Nat.add_le_add_right ht 1

theorem cutPartition_exists (lo hi : ℚ) (hw : lo < hi) (cs : List ℚ) :
    ∃ rs : List (Run Unit), Partition lo hi rs ∧ rs.length ≤ cs.length+1 ∧
      (∀ c ∈ cs, ∀ r ∈ rs, ¬(r.lower < c ∧ c < r.upper)) ∧
      (∀ r ∈ rs, (r.lower = lo ∨ r.lower ∈ cs) ∧ (r.upper = hi ∨ r.upper ∈ cs)) := by
  induction cs with
  | nil =>
    refine ⟨[⟨lo,hi,()⟩],?_,by simp,by simp,?_⟩
    · simpa [splitOne] using splitOne_partition lo (⟨lo,hi,()⟩ : Run Unit) hw
    · intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      exact ⟨Or.inl rfl,Or.inl rfl⟩
  | cons c cs ih =>
    obtain ⟨rs,hp,hlen,hno,hend⟩ := ih
    refine ⟨splitAll c rs,?_,?_,?_,?_⟩
    · exact partition_refine lo hi rs (splitOne c) hp (fun r hr => splitOne_partition c r (hp.bounds r hr).2.1)
    · have hs := splitAll_length c rs hp.ordered
      simp only [List.length_cons]
      omega
    · intro d hd s hs
      obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp hs
      rcases List.mem_cons.mp hd with rfl | hd
      · exact splitOne_no_cut d r s hs
      · have hb := splitOne_data c r s hs
        intro hi'
        exact hno d hd r hr ⟨hb.1.trans_lt hi'.1,hi'.2.trans_le hb.2.1⟩
    · intro s hs
      obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp hs
      have hb := splitOne_data c r s hs
      have he := hend r hr
      constructor
      · rcases hb.2.2.1 with hs | hs
        · rw [hs]
          exact he.1.imp_right (List.mem_cons_of_mem _)
        · exact Or.inr (hs ▸ List.mem_cons_self)
      · rcases hb.2.2.2 with hs | hs
        · rw [hs]
          exact he.2.imp_right (List.mem_cons_of_mem _)
        · exact Or.inr (hs ▸ List.mem_cons_self)

#print axioms cutPartition_exists
#print axioms fold_endpoint
#print axioms Partition.no_endpoint_of_constant
#print axioms Partition.unbroken
end CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile.Run
