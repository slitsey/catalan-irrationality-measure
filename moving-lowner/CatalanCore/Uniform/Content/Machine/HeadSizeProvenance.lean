module

public import CatalanCore.Uniform.Content.Machine.HeadSizePrimitiveCuts

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile.PrimitiveCuts
open GuardedDensity MeasureTheory Set Filter PieceBound

theorem single_endpoint {α : Type} (lo hi : ℚ) (v : α) (r : Run α)
    (hr : r ∈ single lo hi v) (c : ℚ) (he : r.Endpoint c) : lo = c ∨ hi = c := by
  unfold single at hr
  split at hr
  · simp only [List.mem_singleton] at hr
    subst r
    exact he
  · simp at hr

theorem single_no_endpoint {α : Type} (lo hi : ℚ) (v : α) (r : Run α)
    (hr : r ∈ single lo hi v) (c : ℚ) (hw : lo < c ∧ c < hi) (he : r.Endpoint c) : False := by
  rcases single_endpoint lo hi v r hr c he with h | h
  · exact (ne_of_lt hw.1) h
  · exact (ne_of_gt hw.2) h

theorem integer_no_endpoint (env : List ℤ) (X U lo hi wlo whi : ℚ) (a : IExpr)
    (hU : 0 < U) (hlo : 1/U ≤ lo) (hwin : lo < hi) (hhi : hi ≤ X) (hwlo : 1/U ≤ wlo)
    (hcuts : ∀ c ∈ integerCuts env X U a, ¬(lo < c ∧ c < hi))
    (r : Run ℤ) (hr : r ∈ integerRuns env wlo whi a) (c : ℚ)
    (hcw : wlo < c ∧ c < whi) (hc : lo < c ∧ c < hi) (he : r.Endpoint c) : False := by
  induction a generalizing r with
  | coefficient k =>
    rcases single_endpoint wlo whi (k.eval env) r hr c he with h | h
    · exact (ne_of_lt hcw.1) h
    · exact (ne_of_gt hcw.2) h
  | floor a => exact floor_no_endpoint env X U lo hi wlo whi a hU hlo hwin hhi hwlo hcuts r hr c hcw hc he
  | add a b ha hb =>
    rcases Run.overlay_endpoint (·+·) _ _ r hr c he with ⟨p,hp,he⟩ | ⟨p,hp,he⟩
    · exact ha (fun c hm => hcuts c (List.mem_append_left _ hm)) p hp he
    · exact hb (fun c hm => hcuts c (List.mem_append_right _ hm)) p hp he
  | neg a ha =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact ha hcuts p hp he
  | mul a b ha hb =>
    rcases Run.overlay_endpoint (·*·) _ _ r hr c he with ⟨p,hp,he⟩ | ⟨p,hp,he⟩
    · exact ha (fun c hm => hcuts c (List.mem_append_left _ hm)) p hp he
    · exact hb (fun c hm => hcuts c (List.mem_append_right _ hm)) p hp he
  | mod a m ha =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact ha hcuts p hp he

theorem guard_no_endpoint (env : List ℤ) (X U lo hi wlo whi : ℚ) (g : Guard)
    (hU : 0 < U) (hlo : 1/U ≤ lo) (hwin : lo < hi) (hhi : hi ≤ X) (hwlo : 1/U ≤ wlo)
    (hcuts : ∀ c ∈ guardCuts env X U g, ¬(lo < c ∧ c < hi))
    (r : Run Bool) (hr : r ∈ guardRuns env wlo whi g) (c : ℚ)
    (hcw : wlo < c ∧ c < whi) (hc : lo < c ∧ c < hi) (he : r.Endpoint c) : False := by
  induction g generalizing r with
  | affine a strict => exact atom_no_endpoint X U lo hi wlo whi _ hlo hwin hhi hcuts r hr c hcw hc he
  | integer a b strict =>
    rcases Run.overlay_endpoint _ _ _ r hr c he with ⟨p,hp,he⟩ | ⟨p,hp,he⟩
    · exact integer_no_endpoint env X U lo hi wlo whi a hU hlo hwin hhi hwlo
        (fun c hm => hcuts c (List.mem_append_left _ hm)) p hp c hcw hc he
    · exact integer_no_endpoint env X U lo hi wlo whi b hU hlo hwin hhi hwlo
        (fun c hm => hcuts c (List.mem_append_right _ hm)) p hp c hcw hc he
  | and a b ha hb =>
    rcases Run.overlay_endpoint (· && ·) _ _ r hr c he with ⟨p,hp,he⟩ | ⟨p,hp,he⟩
    · exact ha (fun c hm => hcuts c (List.mem_append_left _ hm)) p hp he
    · exact hb (fun c hm => hcuts c (List.mem_append_right _ hm)) p hp he
  | or a b ha hb =>
    rcases Run.overlay_endpoint (· || ·) _ _ r hr c he with ⟨p,hp,he⟩ | ⟨p,hp,he⟩
    · exact ha (fun c hm => hcuts c (List.mem_append_left _ hm)) p hp he
    · exact hb (fun c hm => hcuts c (List.mem_append_right _ hm)) p hp he
  | not a ha =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact ha hcuts p hp he

theorem extremumRun_endpoint (isMin : Bool) (p : Run (Form × Form)) (r : Run Form)
    (hr : r ∈ extremumRun isMin p) (c : ℚ) (he : r.Endpoint c) :
    p.Endpoint c ∨ (crossing p.value.1 p.value.2 = some c ∧ p.lower < c ∧ c < p.upper) := by
  dsimp only [extremumRun] at hr
  cases hroot : crossing p.value.1 p.value.2 with
  | none =>
    simp only [hroot] at hr
    exact Or.inl (single_endpoint _ _ _ r hr c he)
  | some t =>
    simp only [hroot] at hr
    split at hr
    · rename_i ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · rcases he with he | he
        · exact Or.inl (Or.inl he)
        · change t = c at he
          exact Or.inr ⟨congrArg some he,he ▸ ht⟩
      · rcases he with he | he
        · change t = c at he
          exact Or.inr ⟨congrArg some he,he ▸ ht⟩
        · exact Or.inl (Or.inr he)
    · exact Or.inl (single_endpoint _ _ _ r hr c he)

theorem extrema_endpoint_mem (isMin : Bool) (as bs : List (Run Form))
    (f g : ℝ → ℝ) (lo hi : ℚ) (cs : List ℚ) (c : ℚ)
    (hc : (c : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ)) (hcover : CrossingCover f g lo hi cs)
    (hsa : ∀ a ∈ as, ∀ y ∈ Ioo (lo : ℝ) (hi : ℝ), a.Active y → formValue a.value y = f y)
    (hsb : ∀ b ∈ bs, ∀ y ∈ Ioo (lo : ℝ) (hi : ℝ), b.Active y → formValue b.value y = g y)
    (ha : ∀ a ∈ as, a.Endpoint c → c ∈ cs) (hb : ∀ b ∈ bs, b.Endpoint c → c ∈ cs)
    (r : Run Form) (hr : r ∈ extrema isMin as bs) (he : r.Endpoint c) : c ∈ cs := by
  obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hr
  rcases extremumRun_endpoint isMin p r hr c he with hinherit | hroot
  · rcases Run.overlay_endpoint Prod.mk as bs p hp c hinherit with ⟨a,ha',he⟩ | ⟨b,hb',he⟩
    · exact ha a ha' he
    · exact hb b hb' he
  · obtain ⟨a,ha',b,hb',hp⟩ := Run.overlay_sound Prod.mk as bs p hp
    have hx : p.Active (c : ℝ) := ⟨by exact_mod_cast hroot.2.1,by exact_mod_cast hroot.2.2⟩
    have hv := Run.overlap_active Prod.mk a b p hp (c : ℝ) hx
    exact hcover a b c hc hv.1 hv.2.1 (hsa a ha') (hsb b hb')
      (by simpa only [hv.2.2] using hroot.1)

theorem frozen_hasPieces (E : GExpr) (B : ℕ) (env : List ℤ) (X U lo hi : ℚ)
    (hU : 0 < U) (hlo : 1/U ≤ lo) (hwin : lo < hi) (hhi : hi ≤ X)
    (he : ∀ z ∈ env, |(z : ℝ)| ≤ (B : ℝ))
    (hc : ∀ c ∈ exprCuts B X U env E, ¬(lo < c ∧ c < hi)) :
    HasPieces (fun x => E.contAt env x) lo hi ((E.size B X U)^6) := by
  have hle := frozen_leaves E B env X U lo hi hU hlo hwin hhi he
  exact (((frozen env lo hi E).hasPieces lo hi).mono (Nat.pow_le_pow_left hle 6)).congr
    (fun x hx => frozen_value E B env X U lo hi hU hlo hwin hhi he hc x hx)

theorem frozen_rootsCovered (E : GExpr) (B : ℕ) (env : List ℤ) (X U lo hi : ℚ)
    (hU : 0 < U) (hlo : 1/U ≤ lo) (hwin : lo < hi) (hhi : hi ≤ X)
    (he : ∀ z ∈ env, |(z : ℝ)| ≤ (B : ℝ)) :
    ∃ cs : List ℚ, (frozen env lo hi E).RootsCovered lo hi cs ∧ cs.length ≤ (E.size B X U)^7 := by
  obtain ⟨cs,hc,hl⟩ := (frozen env lo hi E).rootsCovered lo hi
  exact ⟨cs,hc,hl.trans (Nat.pow_le_pow_left (frozen_leaves E B env X U lo hi hU hlo hwin hhi he) 7)⟩


/-- Every actual compiler endpoint inside an uncut primitive component is
charged to one of that component's frozen binary-node crossing covers. -/
theorem compileAt_endpoint_covered (E : GExpr) (B : ℕ) (env : List ℤ)
    (X U lo hi wlo whi : ℚ) (hU : 0 < U) (hlo : 1/U ≤ lo) (hwin : lo < hi) (hhi : hi ≤ X)
    (hwlo : 1/U ≤ wlo) (henv : ∀ z ∈ env, |(z : ℝ)| ≤ (B : ℝ))
    (hcuts : ∀ c ∈ exprCuts B X U env E, ¬(lo < c ∧ c < hi))
    (cs : List ℚ) (hcover : (frozen env lo hi E).RootsCovered lo hi cs)
    (r : Run Form) (hr : r ∈ compileAt env wlo whi E) (c : ℚ)
    (hcw : wlo < c ∧ c < whi) (hc : lo < c ∧ c < hi) (hend : r.Endpoint c) : c ∈ cs := by
  classical
  have hcR : (c : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ) := ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  have hmid := midpoint_mem lo hi hwin
  induction E generalizing B env wlo whi r with
  | affine a b offset => exact False.elim (single_no_endpoint wlo whi _ r hr c hcw hend)
  | integer a =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact False.elim (integer_no_endpoint env X U lo hi wlo whi a hU hlo hwin hhi hwlo hcuts p hp c hcw hc hend)
  | add a b ha hb =>
    rcases Run.overlay_endpoint addForms _ _ r hr c hend with ⟨p,hp,he⟩ | ⟨p,hp,he⟩
    · exact ha B env wlo whi hwlo henv (fun c hm => hcuts c (List.mem_append_left _ hm)) hcover.1 p hp hcw he
    · exact hb B env wlo whi hwlo henv (fun c hm => hcuts c (List.mem_append_right _ hm)) hcover.2.1 p hp hcw he
  | scale k a ha =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact ha B env wlo whi hwlo henv hcuts hcover p hp hcw hend
  | indexScale k a ha =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact ha B env wlo whi hwlo henv hcuts hcover p hp hcw hend
  | choose g a b ha hb =>
    obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hr
    have hw0 := (one_div_pos.mpr hU).trans_le hwlo
    have hpB := (guardRuns_partition env wlo whi g hw0).bounds p hp
    have hp0 := hw0.trans_le hpB.1
    have hgp : ∀ d ∈ guardCuts env X U g, ¬(lo < d ∧ d < hi) :=
      fun d hm => hcuts d (List.mem_append_left _ (List.mem_append_left _ hm))
    have hpbad : ¬(p.lower = c ∨ p.upper = c) := fun he =>
      guard_no_endpoint env X U lo hi wlo whi g hU hlo hwin hhi hwlo hgp p hp c hcw hc he
    obtain ⟨v,hv⟩ := guard_constant env X U g lo hi hU hlo hwin hhi hgp
    by_cases hval : p.value = true
    · simp only [if_pos hval] at hr
      have hpc := (compileAt_partition a env p.lower p.upper hp0).endpoint_strict r hr c hend hpbad
      have hpcR : p.Active (c : ℝ) := ⟨by exact_mod_cast hpc.1,by exact_mod_cast hpc.2⟩
      have hgc := (guardRuns_sound env wlo whi g hw0 p hp (c : ℝ) hpcR).mp hval
      have hgm := (hv _ hmid).mpr ((hv _ hcR).mp hgc)
      have hcov : (frozen env lo hi a).RootsCovered lo hi cs := by
        simpa only [frozen,if_pos hgm] using hcover
      exact ha B env p.lower p.upper (hwlo.trans hpB.1) henv
        (fun d hm => hcuts d (List.mem_append_left _ (List.mem_append_right _ hm))) hcov r hr hpc hend
    · simp only [if_neg hval] at hr
      have hpc := (compileAt_partition b env p.lower p.upper hp0).endpoint_strict r hr c hend hpbad
      have hpcR : p.Active (c : ℝ) := ⟨by exact_mod_cast hpc.1,by exact_mod_cast hpc.2⟩
      have hgc : ¬g.cont env (c : ℝ) := fun hg =>
        hval ((guardRuns_sound env wlo whi g hw0 p hp (c : ℝ) hpcR).mpr hg)
      have hgm : ¬g.cont env (((lo+hi)/2 : ℚ) : ℝ) := fun hg =>
        hgc ((hv _ hcR).mpr ((hv _ hmid).mp hg))
      have hcov : (frozen env lo hi b).RootsCovered lo hi cs := by
        simpa only [frozen,if_neg hgm] using hcover
      exact hb B env p.lower p.upper (hwlo.trans hpB.1) henv
        (fun d hm => hcuts d (List.mem_append_right _ hm)) hcov r hr hpc hend
  | min a b ha hb =>
    have hca : ∀ d ∈ exprCuts B X U env a, ¬(lo < d ∧ d < hi) := fun d hm => hcuts d (List.mem_append_left _ hm)
    have hcb : ∀ d ∈ exprCuts B X U env b, ¬(lo < d ∧ d < hi) := fun d hm => hcuts d (List.mem_append_right _ hm)
    apply extrema_endpoint_mem true _ _ (frozen env lo hi a).value (frozen env lo hi b).value lo hi cs c hcR hcover.2.2
      (fun p hp y hy hpy => (compileAt_sound a env wlo whi ((one_div_pos.mpr hU).trans_le hwlo) p hp y hpy).trans
        (frozen_value a B env X U lo hi hU hlo hwin hhi henv hca y hy).symm)
      (fun p hp y hy hpy => (compileAt_sound b env wlo whi ((one_div_pos.mpr hU).trans_le hwlo) p hp y hpy).trans
        (frozen_value b B env X U lo hi hU hlo hwin hhi henv hcb y hy).symm)
      (fun p hp he => ha B env wlo whi hwlo henv hca hcover.1 p hp hcw he)
      (fun p hp he => hb B env wlo whi hwlo henv hcb hcover.2.1 p hp hcw he) r hr hend
  | max a b ha hb =>
    have hca : ∀ d ∈ exprCuts B X U env a, ¬(lo < d ∧ d < hi) := fun d hm => hcuts d (List.mem_append_left _ hm)
    have hcb : ∀ d ∈ exprCuts B X U env b, ¬(lo < d ∧ d < hi) := fun d hm => hcuts d (List.mem_append_right _ hm)
    apply extrema_endpoint_mem false _ _ (frozen env lo hi a).value (frozen env lo hi b).value lo hi cs c hcR hcover.2.2
      (fun p hp y hy hpy => (compileAt_sound a env wlo whi ((one_div_pos.mpr hU).trans_le hwlo) p hp y hpy).trans
        (frozen_value a B env X U lo hi hU hlo hwin hhi henv hca y hy).symm)
      (fun p hp y hy hpy => (compileAt_sound b env wlo whi ((one_div_pos.mpr hU).trans_le hwlo) p hp y hpy).trans
        (frozen_value b B env X U lo hi hU hlo hwin hhi henv hcb y hy).symm)
      (fun p hp he => ha B env wlo whi hwlo henv hca hcover.1 p hp hcw he)
      (fun p hp he => hb B env wlo whi hwlo henv hcb hcover.2.1 p hp hcw he) r hr hend
  | sum l h body ih =>
    obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hr
    have hw0 := (one_div_pos.mpr hU).trans_le hwlo
    have hpPart := Run.partition_overlay Prod.mk wlo whi _ _
      (integerRuns_partition env wlo whi l hw0) (integerRuns_partition env wlo whi h hw0)
    have hpB := hpPart.bounds p hp
    have hp0 := hw0.trans_le hpB.1
    have hcl : ∀ d ∈ integerCuts env X U l, ¬(lo < d ∧ d < hi) :=
      fun d hm => hcuts d (List.mem_append_left _ (List.mem_append_left _ hm))
    have hch : ∀ d ∈ integerCuts env X U h, ¬(lo < d ∧ d < hi) :=
      fun d hm => hcuts d (List.mem_append_left _ (List.mem_append_right _ hm))
    have hpbad : ¬(p.lower = c ∨ p.upper = c) := by
      intro he
      rcases Run.overlay_endpoint Prod.mk _ _ p hp c he with ⟨q,hq,he⟩ | ⟨q,hq,he⟩
      · exact integer_no_endpoint env X U lo hi wlo whi l hU hlo hwin hhi hwlo hcl q hq c hcw hc he
      · exact integer_no_endpoint env X U lo hi wlo whi h hU hlo hwin hhi hwlo hch q hq c hcw hc he
    rcases Run.fold_endpoint addForms (fun i => compileAt (i::env) p.lower p.upper body)
      (GExpr.indices p.value.1 p.value.2) (single p.lower p.upper ⟨0,0⟩) r hr c hend with hz | hbody
    · obtain ⟨q,hq,he⟩ := hz
      exact False.elim (hpbad (single_endpoint p.lower p.upper _ q hq c he))
    · obtain ⟨i,hi',q,hq,heq⟩ := hbody
      have hpc := (compileAt_partition body (i::env) p.lower p.upper hp0).endpoint_strict q hq c heq hpbad
      have hpcR : p.Active (c : ℝ) := ⟨by exact_mod_cast hpc.1,by exact_mod_cast hpc.2⟩
      obtain ⟨lr,hlr,ur,hur,hp'⟩ := Run.overlay_sound Prod.mk _ _ p hp
      have hpa := Run.overlap_active Prod.mk lr ur p hp' (c : ℝ) hpcR
      have hlc : p.value.1 = l.cont env (c : ℝ) := by
        rw [hpa.2.2]
        exact integerRuns_sound env wlo whi l hw0 lr hlr (c : ℝ) hpa.1
      have hhc : p.value.2 = h.cont env (c : ℝ) := by
        rw [hpa.2.2]
        exact integerRuns_sound env wlo whi h hw0 ur hur (c : ℝ) hpa.2.1
      obtain ⟨kl,hkl⟩ := integer_constant env X U l lo hi hU hlo hwin hhi hcl
      obtain ⟨kh,hkh⟩ := integer_constant env X U h lo hi hU hlo hwin hhi hch
      have hlmid := hlc.trans ((hkl _ hcR).trans (hkl _ hmid).symm)
      have hhmid := hhc.trans ((hkh _ hcR).trans (hkh _ hmid).symm)
      rw [hlmid,hhmid] at hi'
      let N := l.bound B X U+h.bound B X U
      have hiN := bounded_index B env X U lo hi l h hU hlo hwin hhi henv i hi'
      have hbounds := (mem_indices_iff _ _ _).mp hiN
      have hiR : |(i : ℝ)| ≤ (N : ℝ) := by exact_mod_cast (abs_le.mpr hbounds : |i| ≤ (N : ℤ))
      have hcov := (formula_fold_roots _ (fun j => frozen (j::env) lo hi body) (.affine ⟨0,0⟩) lo hi cs hcover).2 i hi'
      exact ih _ (i::env) p.lower p.upper (hwlo.trans hpB.1)
        (GExpr.HeadBound.env_cons_abs_le B N env i henv hiR)
        (fun d hm => hcuts d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hiN,hm⟩)))
        hcov q hq hpc heq
  | labels order body ih =>
    rcases Run.fold_endpoint addForms (fun i => compileAt (i::env) wlo whi body)
      order (single wlo whi ⟨0,0⟩) r hr c hend with hz | hbody
    · obtain ⟨q,hq,he⟩ := hz
      exact False.elim (single_no_endpoint wlo whi _ q hq c hcw he)
    · obtain ⟨i,hi',q,hq,heq⟩ := hbody
      have hcov := (formula_fold_roots order (fun j => frozen (j::env) lo hi body) (.affine ⟨0,0⟩) lo hi cs hcover).2 i hi'
      exact ih _ (i::env) wlo whi hwlo
        (GExpr.HeadBound.env_cons_abs_le B _ env i henv (GExpr.HeadBound.label_abs_le order i hi'))
        (fun d hm => hcuts d (List.mem_flatMap.mpr ⟨i,hi',hm⟩)) hcov q hq hcw heq
  | residue a =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact False.elim (floor_no_endpoint env X U lo hi wlo whi a.toAffine hU hlo hwin hhi hwlo hcuts p hp c hcw hc hend)

theorem list_cover_union {α β : Type} (as : List α) (P : α → β → Prop) (M : ℕ)
    (h : ∀ a ∈ as, ∃ bs : List β, bs.length ≤ M ∧ ∀ b, P a b → b ∈ bs) :
    ∃ bs : List β, bs.length ≤ as.length*M ∧ ∀ a ∈ as, ∀ b, P a b → b ∈ bs := by
  induction as with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a as ih =>
    obtain ⟨bs,hbs,hcover⟩ := h a List.mem_cons_self
    obtain ⟨ds,hds,hrest⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨bs++ds,?_,?_⟩
    · simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · intro b hb c hc
      rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_append_left _ (hcover c hc)
      · exact List.mem_append_right _ (hrest b hb c hc)

#print axioms compileAt_endpoint_covered
#print axioms GExpr.HeadCompile.PrimitiveCuts.frozen_hasPieces
#print axioms GExpr.HeadCompile.PrimitiveCuts.frozen_rootsCovered
#print axioms GExpr.HeadCompile.PrimitiveCuts.extrema_endpoint_mem
#print axioms GExpr.HeadCompile.PrimitiveCuts.guard_no_endpoint
end CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile.PrimitiveCuts

namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity MeasureTheory Set Filter GExpr.HeadCompile GExpr.HeadCompile.PrimitiveCuts

theorem GExpr.headSeams_length (E : GExpr) (X U : ℚ) :
    (E.headSeams X U).length ≤ E.seamBound X U := by
  classical
  by_cases hw : 0 < U ∧ 1/U < X
  · let C := exprCuts 0 X U [] E
    let J := E.jumps 0 X U
    let S := (E.size 0 X U)^7
    have hC : C.length ≤ J := exprCuts_length 0 X U [] E hw.1 hw.2 (by simp)
    have hpHead := compileAt_partition E [] (1/U) X (one_div_pos.mpr hw.1)
    have heq : E.headSeams X U = ((GExpr.HeadCompile.compileAt [] (1/U) X E).drop 1).map (fun p => p.lower) := by
      simp only [GExpr.headSeams,Kernel.runs_eq,runs,if_pos hw]
    have hHead : ∀ c ∈ E.headSeams X U, (1/U < c ∧ c < X) ∧
        ∃ r ∈ GExpr.HeadCompile.compileAt [] (1/U) X E, r.Endpoint c := by
      intro c hc
      rw [heq] at hc
      have hb := hpHead.cut_bounds c hc
      obtain ⟨r,hr,he⟩ := List.mem_map.mp hc
      exact ⟨hb,r,(List.drop_sublist 1 (GExpr.HeadCompile.compileAt [] (1/U) X E)).subset hr,Or.inl he⟩
    obtain ⟨parts,hp,hplen,hNo,hEnds⟩ := Run.cutPartition_exists (1/U) X hw.2 C
    have hlocal : ∀ p ∈ parts, ∃ cs : List ℚ, cs.length ≤ S ∧
        ∀ c, c ∈ E.headSeams X U ∧ p.Active (c : ℝ) → c ∈ cs := by
      intro p hp'
      have hb := hp.bounds p hp'
      obtain ⟨cs,hcover,hlen⟩ := frozen_rootsCovered E 0 [] X U p.lower p.upper hw.1 hb.1 hb.2.1 hb.2.2 (by simp)
      refine ⟨cs,hlen,?_⟩
      intro c hc
      have hh := hHead c hc.1
      obtain ⟨r,hr,he⟩ := hh.2
      have hcP : p.lower < c ∧ c < p.upper :=
        ⟨Rat.cast_lt.mp hc.2.1,Rat.cast_lt.mp hc.2.2⟩
      exact compileAt_endpoint_covered E 0 [] X U p.lower p.upper (1/U) X
        hw.1 hb.1 hb.2.1 hb.2.2 (le_refl _) (by simp)
        (fun d hd => hNo d hd p hp') cs hcover r hr c hh.1 hcP he
    obtain ⟨all,hlen,hAll⟩ := list_cover_union parts
      (fun p c => c ∈ E.headSeams X U ∧ p.Active (c : ℝ)) S hlocal
    have hsub : E.headSeams X U ⊆ C++all := by
      intro c hc
      by_cases hcC : c ∈ C
      · exact List.mem_append_left _ hcC
      · have hh := (hHead c hc).1
        have hcR : (c : ℝ) ∈ Ioo ((1/U : ℚ) : ℝ) (X : ℝ) :=
          ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
        obtain ⟨p,hp',hpcR⟩ := hp.covers_closed (c : ℝ) hcR
        have hpcQ : p.lower ≤ c ∧ c ≤ p.upper := ⟨by exact_mod_cast hpcR.1,by exact_mod_cast hpcR.2⟩
        have hpc : p.lower < c ∧ c < p.upper := by
          constructor
          · apply lt_of_le_of_ne hpcQ.1
            intro he
            rcases (hEnds p hp').1 with hl | hl
            · exact (ne_of_lt hh.1) (hl.symm.trans he)
            · exact hcC (he ▸ hl)
          · apply lt_of_le_of_ne hpcQ.2
            intro he
            rcases (hEnds p hp').2 with hu | hu
            · exact (ne_of_lt hh.2) (he.trans hu)
            · exact hcC (he.symm ▸ hu)
        exact List.mem_append_right _ (hAll p hp' c ⟨hc,by
          exact ⟨by exact_mod_cast hpc.1,by exact_mod_cast hpc.2⟩⟩)
    have hlenHead := (headSeams_nodup E X U).length_le_of_subset hsub
    have hall : all.length ≤ (J+1)*S := hlen.trans
      (Nat.mul_le_mul_right S (hplen.trans (Nat.add_le_add_right hC 1)))
    change (E.headSeams X U).length ≤ J+(J+1)*S
    exact hlenHead.trans (by simpa only [List.length_append] using Nat.add_le_add hC hall)
  · rw [headSeams_nil_of_bad_window E X U hw]
    exact Nat.zero_le _

#print axioms GExpr.headSeams_length
end CatalanCore.Uniform.Content.Generic.UR
