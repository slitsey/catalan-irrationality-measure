module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntRun
public import CatalanCore.Uniform.Content.Machine.IntEval.IntForm
public import CatalanCore.Uniform.Content.Machine.HeadCompile

/-! # Integer evaluator, IE5: maximum and minimum of run lists

`extremaI` is `HeadCompile.extrema` over integer forms at one denominator `D`: the crossing of two
forms is the integer fraction `(Vb-Ua...)`, the midpoint comparison is a cross-multiplied integer test.
`extremaI_toRun`: mapping to plain runs of `Form` gives exactly the plain `extrema`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
open CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile (Run)

/-! ### The plain run algebra commutes with maps on the values -/

section plainmaps

variable {α α' β β' γ γ' : Type}

theorem plain_overlap_comap (f : α' → β' → γ) (g : α → α') (h : β → β') (a : Run α) (b : Run β) :
    Run.overlap f (Run.map g a) (Run.map h b) = Run.overlap (fun x y => f (g x) (h y)) a b := by
  simp [Run.overlap, Run.map]

theorem plain_overlap_postmap (f : α → β → γ) (k : γ → γ') (a : Run α) (b : Run β) :
    (Run.overlap f a b).map (Run.map k) = Run.overlap (fun x y => k (f x y)) a b := by
  unfold Run.overlap
  dsimp only
  split_ifs <;> simp [Run.map]

theorem plain_sweepOne_comap (f : α' → β' → γ) (g : α → α') (h : β → β') (a : Run α) :
    ∀ bs : List (Run β),
      (Run.sweepOne f (Run.map g a) (bs.map (Run.map h))).1 =
          (Run.sweepOne (fun x y => f (g x) (h y)) a bs).1 ∧
        (Run.sweepOne f (Run.map g a) (bs.map (Run.map h))).2 =
          (Run.sweepOne (fun x y => f (g x) (h y)) a bs).2.map (Run.map h)
  | [] => by simp [Run.sweepOne]
  | b :: bs => by
    have ih := plain_sweepOne_comap f g h a bs
    have hu1 : (Run.map g a).upper = a.upper := rfl
    have hu2 : (Run.map h b).upper = b.upper := rfl
    simp only [List.map_cons, Run.sweepOne, plain_overlap_comap, hu1, hu2]
    by_cases h1 : a.upper < b.upper
    · simp [h1]
    · by_cases h2 : a.upper = b.upper
      · simp [h1, h2]
      · simp only [h1, h2, if_false, List.map_cons]
        exact ⟨by rw [ih.1], ih.2⟩

theorem plain_sweepOne_postmap (f : α → β → γ) (k : γ → γ') (a : Run α) :
    ∀ bs : List (Run β),
      (Run.sweepOne f a bs).1.map (Run.map k) =
          (Run.sweepOne (fun x y => k (f x y)) a bs).1 ∧
        (Run.sweepOne f a bs).2 = (Run.sweepOne (fun x y => k (f x y)) a bs).2
  | [] => by simp [Run.sweepOne]
  | b :: bs => by
    have ih := plain_sweepOne_postmap f k a bs
    simp only [Run.sweepOne]
    by_cases h1 : a.upper < b.upper
    · simp [h1, plain_overlap_postmap]
    · by_cases h2 : a.upper = b.upper
      · simp [h1, h2, plain_overlap_postmap]
      · simp only [h1, h2, if_false, List.map_append]
        exact ⟨by rw [plain_overlap_postmap, ih.1], ih.2⟩

theorem plain_overlay_comap (f : α' → β' → γ) (g : α → α') (h : β → β') :
    ∀ (as : List (Run α)) (bs : List (Run β)),
      Run.overlay f (as.map (Run.map g)) (bs.map (Run.map h)) =
        Run.overlay (fun x y => f (g x) (h y)) as bs
  | [], bs => by simp [Run.overlay]
  | a :: as, bs => by
    have e := plain_sweepOne_comap f g h a bs
    simp only [List.map_cons, Run.overlay]
    rw [e.1, e.2, plain_overlay_comap f g h as]

theorem plain_overlay_postmap (f : α → β → γ) (k : γ → γ') :
    ∀ (as : List (Run α)) (bs : List (Run β)),
      (Run.overlay f as bs).map (Run.map k) = Run.overlay (fun x y => k (f x y)) as bs
  | [], bs => by simp [Run.overlay]
  | a :: as, bs => by
    have e := plain_sweepOne_postmap f k a bs
    simp only [Run.overlay, List.map_append]
    rw [e.1, plain_overlay_postmap f k as, e.2]

end plainmaps

/-! ### Integer forms and runs -/

/-- The plain run of a run of integer forms. -/
def R.toRunF (D : ℕ) (r : R F) : Run Form := ⟨r.lo.toRat, r.hi.toRat, toForm D r.val⟩

/-- Same for a pair of forms. -/
def R.toRunP (D : ℕ) (r : R (F × F)) : Run (Form × Form) :=
  ⟨r.lo.toRat, r.hi.toRat, (toForm D r.val.1, toForm D r.val.2)⟩

theorem toRunF_eq (D : ℕ) (r : R F) : r.toRunF D = Run.map (toForm D) r.toRun := rfl

/-- The value of an integer form at a point, scaled by the point's positive denominator. -/
def valF (f : F) (x : Pt) : ℤ := f.1 * (x.den : ℤ) + f.2 * x.num

def pickI (isMin : Bool) (a b : F) (x : Pt) : F :=
  if (if isMin then decide (valF a x ≤ valF b x) else decide (valF b x ≤ valF a x)) = true then a else b

/-- The crossing of two integer forms: `(Ub - Ua) / (Va - Vb)` with a positive denominator. -/
def crossPt (a b : F) : Pt :=
  if 0 < a.2 - b.2 then ⟨b.1 - a.1, (a.2 - b.2).toNat⟩ else ⟨-(b.1 - a.1), (-(a.2 - b.2)).toNat⟩

def extremumRunI (isMin : Bool) (p : R (F × F)) : List (R F) :=
  let a := p.val.1
  let b := p.val.2
  if a.2 = b.2 then single p.lo p.hi (pickI isMin a b (p.lo.mid p.hi))
  else
    let c := crossPt a b
    if p.lo.lt c && c.lt p.hi then
      [⟨p.lo, c, pickI isMin a b (p.lo.mid c)⟩, ⟨c, p.hi, pickI isMin a b (c.mid p.hi)⟩]
    else single p.lo p.hi (pickI isMin a b (p.lo.mid p.hi))

def extremaI (isMin : Bool) (as bs : List (R F)) : List (R F) :=
  (overlay Prod.mk as bs).flatMap (extremumRunI isMin)

/-! ### Equality with the plain `extrema` -/

variable {D : ℕ}

theorem single_toRunF (hD : 0 < D) (lo hi : Pt) (hl : lo.Ok) (hh : hi.Ok) (v : F) :
    (single lo hi v).map (R.toRunF D) =
      GExpr.HeadCompile.single lo.toRat hi.toRat (toForm D v) := by
  unfold single GExpr.HeadCompile.single
  by_cases h : lo.lt hi = true
  · rw [if_pos h, if_pos ((Pt.lt_iff hl hh).mp h)]; rfl
  · rw [if_neg h, if_neg (fun h' => h ((Pt.lt_iff hl hh).mpr h'))]; rfl

theorem pickI_toForm (hD : 0 < D) (isMin : Bool) (a b : F) (x : Pt) (hx : x.Ok) :
    toForm D (pickI isMin a b x) =
      GExpr.HeadCompile.pick isMin (toForm D a) (toForm D b) x.toRat := by
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hxd : (0 : ℚ) < x.den := by exact_mod_cast hx
  have hform : ∀ f : F, GExpr.HeadCompile.formQ (toForm D f) x.toRat = (valF f x : ℚ) / (D * x.den) := by
    intro f
    simp only [GExpr.HeadCompile.formQ, toForm_eq, Pt.toRat, valF]
    push_cast
    field_simp
  unfold pickI GExpr.HeadCompile.pick
  have hle : ∀ f g : F, GExpr.HeadCompile.formQ (toForm D f) x.toRat ≤ GExpr.HeadCompile.formQ (toForm D g) x.toRat ↔
      valF f x ≤ valF g x := by
    intro f g
    rw [hform, hform, div_le_div_iff_of_pos_right (by positivity)]
    exact_mod_cast Iff.rfl
  by_cases hm : isMin = true
  · subst hm
    simp only [if_true, decide_eq_true_eq]
    by_cases h : valF a x ≤ valF b x
    · rw [if_pos h, if_pos ((hle a b).mpr h)]
    · rw [if_neg h, if_neg (fun h' => h ((hle a b).mp h'))]
  · have hm' : isMin = false := by simpa using hm
    subst hm'
    simp only [Bool.false_eq_true, if_false, decide_eq_true_eq]
    by_cases h : valF b x ≤ valF a x
    · rw [if_pos h, if_pos ((hle b a).mpr h)]
    · rw [if_neg h, if_neg (fun h' => h ((hle b a).mp h'))]

theorem crossPt_ok (a b : F) (h : a.2 ≠ b.2) : (crossPt a b).Ok := by
  unfold crossPt Pt.Ok
  split <;> simp <;> omega

theorem crossPt_toRat (hD : 0 < D) (a b : F) (h : a.2 ≠ b.2) :
    (crossPt a b).toRat = ((toForm D b).u - (toForm D a).u) / ((toForm D a).v - (toForm D b).v) := by
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hne : ((a.2 : ℚ) - b.2) ≠ 0 := by
    intro h2; apply h; exact_mod_cast sub_eq_zero.mp h2
  simp only [toForm_eq]
  unfold crossPt Pt.toRat
  by_cases hp : 0 < a.2 - b.2
  · rw [if_pos hp]
    simp only
    have : (((a.2 - b.2).toNat : ℕ) : ℤ) = a.2 - b.2 := Int.toNat_of_nonneg hp.le
    have hq : (((a.2 - b.2).toNat : ℕ) : ℚ) = (a.2 : ℚ) - b.2 := by exact_mod_cast this
    rw [hq]
    push_cast
    field_simp
  · rw [if_neg hp]
    simp only
    have hn : 0 ≤ -(a.2 - b.2) := by omega
    have : (((-(a.2 - b.2)).toNat : ℕ) : ℤ) = -(a.2 - b.2) := Int.toNat_of_nonneg hn
    have hq : (((-(a.2 - b.2)).toNat : ℕ) : ℚ) = -((a.2 : ℚ) - b.2) := by exact_mod_cast this
    rw [hq]
    push_cast
    field_simp

theorem extremumRunI_ok (isMin : Bool) (p : R (F × F)) (hp : p.Ok) :
    ∀ r ∈ extremumRunI isMin p, r.Ok := by
  obtain ⟨lo, hi, a, b⟩ := p
  obtain ⟨hl, hh⟩ := hp
  unfold extremumRunI
  simp only
  by_cases h : a.2 = b.2
  · rw [if_pos h]; exact single_ok _ _ _ hl hh
  · rw [if_neg h]
    have hco := crossPt_ok a b h
    by_cases hc : (lo.lt (crossPt a b) && (crossPt a b).lt hi) = true
    · rw [if_pos hc]
      intro r hr
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨hl, hco⟩
      · exact ⟨hco, hh⟩
    · rw [if_neg hc]; exact single_ok _ _ _ hl hh

theorem extremumRunI_toRun (hD : 0 < D) (isMin : Bool) (p : R (F × F)) (hp : p.Ok) :
    (extremumRunI isMin p).map (R.toRunF D) =
      GExpr.HeadCompile.extremumRun isMin (R.toRunP D p) := by
  obtain ⟨lo, hi, a, b⟩ := p
  obtain ⟨hl, hh⟩ := hp
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hv : (toForm D a).v = (toForm D b).v ↔ a.2 = b.2 := by
    simp only [toForm_eq]
    rw [div_left_inj' hDq]
    exact ⟨fun h => by exact_mod_cast h, fun h => by rw [h]⟩
  unfold extremumRunI GExpr.HeadCompile.extremumRun GExpr.HeadCompile.crossing R.toRunP
  simp only
  by_cases h : a.2 = b.2
  · rw [if_pos h, if_pos (hv.mpr h)]
    rw [single_toRunF hD lo hi hl hh, pickI_toForm hD _ _ _ _ (Pt.mid_ok hl hh), Pt.mid_toRat hl hh]
  · rw [if_neg h, if_neg (fun h' => h (hv.mp h'))]
    simp only
    have hc := crossPt_toRat hD a b h
    have hco := crossPt_ok a b h
    rw [← hc]
    have hiff : (lo.lt (crossPt a b) && (crossPt a b).lt hi) = true ↔
        (lo.toRat < (crossPt a b).toRat ∧ (crossPt a b).toRat < hi.toRat) := by
      rw [Bool.and_eq_true, Pt.lt_iff hl hco, Pt.lt_iff hco hh]
    by_cases hcond : (lo.lt (crossPt a b) && (crossPt a b).lt hi) = true
    · rw [if_pos hcond, if_pos (hiff.mp hcond)]
      simp only [List.map_cons, List.map_nil, R.toRunF]
      rw [pickI_toForm hD _ _ _ _ (Pt.mid_ok hl hco), pickI_toForm hD _ _ _ _ (Pt.mid_ok hco hh),
        Pt.mid_toRat hl hco, Pt.mid_toRat hco hh]
    · rw [if_neg hcond, if_neg (fun h' => hcond (hiff.mpr h'))]
      rw [single_toRunF hD lo hi hl hh, pickI_toForm hD _ _ _ _ (Pt.mid_ok hl hh), Pt.mid_toRat hl hh]

theorem extremaI_ok (isMin : Bool) (as bs : List (R F)) (has : ∀ r ∈ as, r.Ok) (hbs : ∀ r ∈ bs, r.Ok) :
    ∀ r ∈ extremaI isMin as bs, r.Ok := by
  intro r hr
  unfold extremaI at hr
  obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
  have hpok : p.Ok := by
    have := overlay_ok Prod.mk as bs has hbs p hp
    exact this
  exact extremumRunI_ok isMin p hpok r hr

theorem extremaI_toRun (hD : 0 < D) (isMin : Bool) (as bs : List (R F)) (has : ∀ r ∈ as, r.Ok)
    (hbs : ∀ r ∈ bs, r.Ok) :
    (extremaI isMin as bs).map (R.toRunF D) =
      GExpr.HeadCompile.extrema isMin (as.map (R.toRunF D)) (bs.map (R.toRunF D)) := by
  unfold extremaI GExpr.HeadCompile.extrema
  have e1 : as.map (R.toRunF D) = (as.map R.toRun).map (Run.map (toForm D)) := by
    simp [List.map_map, Function.comp_def, toRunF_eq]
  have e2 : bs.map (R.toRunF D) = (bs.map R.toRun).map (Run.map (toForm D)) := by
    simp [List.map_map, Function.comp_def, toRunF_eq]
  have e3 : (overlay Prod.mk as bs).map (R.toRunP D) =
      Run.overlay (fun x y => (toForm D x, toForm D y)) (as.map R.toRun) (bs.map R.toRun) := by
    have h1 : (overlay Prod.mk as bs).map (R.toRunP D) =
        ((overlay Prod.mk as bs).map R.toRun).map
          (Run.map (fun p : F × F => (toForm D p.1, toForm D p.2))) := by
      rw [List.map_map]; rfl
    rw [h1, overlay_toRun Prod.mk as bs has hbs, plain_overlay_postmap]
  rw [e1, e2, plain_overlay_comap, ← e3, List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro p hp
  have hpok : p.Ok := overlay_ok Prod.mk as bs has hbs p hp
  exact extremumRunI_toRun hD isMin p hpok

end CatalanCore.Uniform.Content.Generic.UR.IntEval
