module

public import CatalanCore.Uniform.Content.Generic.HOL.Dict2
public import CatalanCore.Uniform.Content.Generic.HOL.FrameNode
public import CatalanCore.Uniform.Content.Generic.HOL.FrameRat

@[expose] public section

/-!
# The bridge: HOL's Cauchy designs read through `CauchyFrame` (ledger entry C07, kind C5)

HOL compiles a Cauchy/Löwner design (`HOL/Dict2.CauchyScheme`, dictionary item D(9)) to the point form
`UR/PointForm.cauchyFrame terms geometry`: one pole family per rational term `c (z + s)^{-m}` (coset `s`,
segment order `−m`, character value `c`) and the rule `loewner_cell` carrying the geometry `(a, I)`.  The reader
(`readoff/universal/hol_pairing_resolvents.py`, class `Frame`, `cell_nodes`) takes the alternating frame of size `n`:
`m = a n` extra rows `r + 2i` and extra columns `r + 2i + 1` (`i < m`), the core double nodes `[0, r)` minus `I`
(`ι = 1`), `r = n − m + |I|`; the frame's rational data are the terms.

This module decodes a compiled point form back to that data (`PointForm.cauchyTerms`, `cauchyGeometry`), proves
that decoding inverts the compilation (`cauchyTerms_cauchyFrame`, `cauchyGeometry_cauchyFrame`), builds the
`CauchyFrame` with the reader's node sets (`frameOfCell`, `frameOfCell_R`, `frameOfCell_C`,
`frameOfCell_RC`), and states the end-to-end correctness (`bridge_correct`): for a covered `CauchyScheme` the
construction form of the frame read off the compiled point form is its Löwner matrix.

Geometry parameters (the rule `loewner_cell`): `("type", .str "alternating")`, `("a", .rat a)`,
`("I", .list [.int t, …])` (`FrameGeometry.toParams`).
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open CatalanCore.Uniform.Content.Generic.UR

noncomputable section

/-! ### Geometry parameters -/

/-- The geometry `(a, I)` of an alternating frame: `a` the extras per side per `n`, `I` the removed core nodes. -/
structure FrameGeometry where
  a : ℚ
  I : List ℕ

/-- The rule parameters of the geometry. -/
def FrameGeometry.toParams (g : FrameGeometry) : List (String × Param) :=
  [("type", Param.str "alternating"), ("a", Param.rat g.a), ("I", Param.list (g.I.map (fun t : ℕ => Param.int (t : ℤ))))]

/-- The parameter named `k`. -/
def lookupParam (ps : List (String × Param)) (k : String) : Option Param :=
  (ps.find? fun kv => kv.1 == k).map Prod.snd

def _root_.CatalanCore.Uniform.Content.Generic.UR.Param.toRat? : Param → Option ℚ
  | .rat v => some v
  | .int v => some (v : ℚ)
  | _ => none

def _root_.CatalanCore.Uniform.Content.Generic.UR.Param.toNat? : Param → Option ℕ
  | .int v => if 0 ≤ v then some v.toNat else none
  | _ => none

/-- Parse the geometry (`a` required, `I` defaults to empty). -/
def FrameGeometry.ofParams (ps : List (String × Param)) : Option FrameGeometry :=
  match lookupParam ps "a" >>= Param.toRat? with
  | none => none
  | some a =>
    match lookupParam ps "I" with
    | some (Param.list l) => some ⟨a, l.filterMap Param.toNat?⟩
    | _ => some ⟨a, []⟩

theorem filterMap_toNat (l : List ℕ) :
    l.filterMap (fun x : ℕ => (Param.int (x : ℤ)).toNat?) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.filterMap_cons, Param.toNat?, ih]

theorem FrameGeometry.ofParams_toParams (g : FrameGeometry) : FrameGeometry.ofParams g.toParams = some g := by
  simp [FrameGeometry.toParams, FrameGeometry.ofParams, lookupParam, Param.toRat?, filterMap_toNat]

/-! ### Decoding a compiled point form -/

/-- One pole family `(coset, order, coefficient)`. -/
def _root_.CatalanCore.Uniform.Content.Generic.UR.NodeFamily.toTerm? (F : NodeFamily) : Option (ℚ × ℕ × ℚ) :=
  match F.segments, F.character with
  | [s], some ch => some (F.coset, (-s.order).toNat, ch.value 0)
  | _, _ => none

/-- The rational terms of a Cauchy point form. -/
def _root_.CatalanCore.Uniform.Content.Generic.UR.PointForm.cauchyTerms (pf : PointForm) : Option (List (ℚ × ℕ × ℚ)) :=
  pf.families.mapM NodeFamily.toTerm?

/-- The geometry of the `loewner_cell` rule. -/
def _root_.CatalanCore.Uniform.Content.Generic.UR.PointForm.cauchyGeometry (pf : PointForm) : Option FrameGeometry :=
  match pf.rules.find? fun r => r.rule == "loewner_cell" with
  | some r => FrameGeometry.ofParams r.params
  | none => none

theorem cauchyTerms_cauchyFrame (ts : List (ℚ × ℕ × ℚ)) (geom : List (String × Param)) :
    (cauchyFrame ts geom).cauchyTerms = some ts := by
  unfold PointForm.cauchyTerms cauchyFrame
  simp only
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.mapM_cons, NodeFamily.toTerm?] at ih ⊢
    simp [ih]

theorem cauchyGeometry_cauchyFrame (ts : List (ℚ × ℕ × ℚ)) (g : FrameGeometry) :
    (cauchyFrame ts g.toParams).cauchyGeometry = some g := by
  simp [PointForm.cauchyGeometry, cauchyFrame, FrameGeometry.ofParams_toParams]

/-- The compiled form of a Cauchy scheme is a Cauchy point form. -/
theorem CauchyScheme.compile_cauchyTerms (S : CauchyScheme) : S.compile.cauchyTerms = some S.terms :=
  cauchyTerms_cauchyFrame S.terms S.geometry

/-! ### The reader's node sets -/

/-- The core double nodes `[0, r) ∖ I`. -/
def coreSet (r : ℕ) (I : List ℕ) : Finset ℤ :=
  ((Finset.range r).filter fun t => t ∉ I).image (fun t : ℕ => (t : ℤ))

/-- The row set: core nodes and the extra rows `r + 2i`, `i < m`. -/
def rowSet (r m : ℕ) (I : List ℕ) : Finset ℤ :=
  coreSet r I ∪ (Finset.range m).image (fun i : ℕ => (r : ℤ) + 2 * i)

/-- The column set: core nodes and the extra columns `r + 2i + 1`, `i < m`. -/
def colSet (r m : ℕ) (I : List ℕ) : Finset ℤ :=
  coreSet r I ∪ (Finset.range m).image (fun i : ℕ => (r : ℤ) + 2 * i + 1)

theorem coreSet_lt {r : ℕ} {I : List ℕ} {t : ℤ} (h : t ∈ coreSet r I) : t < r := by
  simp only [coreSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at h
  obtain ⟨u, ⟨hu, _⟩, rfl⟩ := h
  exact_mod_cast hu

theorem rowSet_card (r m : ℕ) (I : List ℕ) :
    (rowSet r m I).card = (coreSet r I).card + m := by
  unfold rowSet
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
    Finset.card_range]
  rw [Finset.disjoint_left]
  intro t ht ht'
  have := coreSet_lt ht
  simp only [Finset.mem_image, Finset.mem_range] at ht'
  obtain ⟨i, _, rfl⟩ := ht'
  omega

theorem colSet_card (r m : ℕ) (I : List ℕ) :
    (colSet r m I).card = (coreSet r I).card + m := by
  unfold colSet
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
    Finset.card_range]
  rw [Finset.disjoint_left]
  intro t ht ht'
  have := coreSet_lt ht
  simp only [Finset.mem_image, Finset.mem_range] at ht'
  obtain ⟨i, _, rfl⟩ := ht'
  omega

theorem rowSet_inter_colSet (r m : ℕ) (I : List ℕ) : rowSet r m I ∩ colSet r m I = coreSet r I := by
  ext t
  simp only [rowSet, colSet, Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨h1 | ⟨i, _, rfl⟩, h2 | ⟨j, _, hj⟩⟩
    · exact h1
    · exact h1
    · exact h2
    · omega
  · intro h
    exact ⟨Or.inl h, Or.inl h⟩

/-! ### The frame of a cell -/

/-- The rational data of the compiled terms `(s, m, c)`. -/
def RatData.ofTerms {K : Type*} [Field K] (ts : List (ℚ × ℕ × ℚ)) : RatData K where
  terms := ts.map fun t => ⟨(t.1 : K), t.2.1, (t.2.2 : K)⟩
  q := 0

/-- **The frame of the alternating cell** `(r, m, I)` of rational data `D` and free constant `x`: the reader's
node sets (`rowSet`, `colSet`, enumerated increasingly), `f_t = Σ_{k<t} r(k)`, diagonal `x + Σ_{k<t} r'(k)` (`ι = 1`, `e₀ = 0`). -/
def frameOfCell {K : Type*} [Field K] (D : RatData K) (x : K) (r m : ℕ) (I : List ℕ) : CauchyFrame K :=
  CauchyFrame.ofRat D x 0 (fun _ => 1)
    ((rowSet r m I).orderEmbOfFin (k := (rowSet r m I).card) rfl)
    ((colSet r m I).orderEmbOfFin (k := (rowSet r m I).card) ((colSet_card r m I).trans (rowSet_card r m I).symm))
    ((rowSet r m I).orderEmbOfFin (k := (rowSet r m I).card) rfl).injective
    ((colSet r m I).orderEmbOfFin (k := (rowSet r m I).card) ((colSet_card r m I).trans (rowSet_card r m I).symm)).injective

theorem frameOfCell_R {K : Type*} [Field K] (D : RatData K) (x : K) (r m : ℕ) (I : List ℕ) :
    (frameOfCell D x r m I).R = rowSet r m I :=
  Finset.image_orderEmbOfFin_univ _ _

theorem frameOfCell_C {K : Type*} [Field K] (D : RatData K) (x : K) (r m : ℕ) (I : List ℕ) :
    (frameOfCell D x r m I).C = colSet r m I :=
  Finset.image_orderEmbOfFin_univ _ _

/-- **The double nodes are exactly the core `[0, r) ∖ I`** (the reader's `ι = 1` nodes). -/
theorem frameOfCell_RC {K : Type*} [Field K] (D : RatData K) (x : K) (r m : ℕ) (I : List ℕ) :
    (frameOfCell D x r m I).R ∩ (frameOfCell D x r m I).C = coreSet r I := by
  rw [frameOfCell_R, frameOfCell_C, rowSet_inter_colSet]

theorem frameOfCell_f {K : Type*} [Field K] (D : RatData K) (x : K) (r m : ℕ) (I : List ℕ) (t : ℕ) :
    (frameOfCell D x r m I).f (t : ℤ) = ∑ k ∈ Finset.range t, D.r (k : K) :=
  CauchyFrame.ofRat_f _ _ _ _ _ _ _ _ t

theorem frameOfCell_d {K : Type*} [Field K] (D : RatData K) (x : K) (r m : ℕ) (I : List ℕ) (t : ℕ) :
    (frameOfCell D x r m I).d (t : ℤ) = x * 1 - 0 + ∑ k ∈ Finset.range t, D.dr (k : K) :=
  CauchyFrame.ofRat_d _ _ _ _ _ _ _ _ t

/-! ### From the point form -/

/-- The cell sizes at scale `n`: `m = ⌊a n⌋`, `r = n − m + |I|` (the reader's `per_prime`). -/
def FrameGeometry.cell (g : FrameGeometry) (n : ℕ) : ℕ × ℕ :=
  let m := ⌊g.a * n⌋₊
  (n - m + g.I.toFinset.card, m)

/-- **The frame of a compiled Cauchy point form at scale `n`** (decode the terms and the geometry, take the
reader's alternating cell). -/
def _root_.CatalanCore.Uniform.Content.Generic.UR.PointForm.cauchyFrameAt (pf : PointForm) (K : Type*) [Field K] (x : K) (n : ℕ) : Option (CauchyFrame K) :=
  match pf.cauchyTerms, pf.cauchyGeometry with
  | some ts, some g => some (frameOfCell (RatData.ofTerms ts) x (g.cell n).1 (g.cell n).2 g.I)
  | _, _ => none

/-- **Bridge (decoding)**: the frame read off `cauchyFrame terms geometry` is the frame of the terms'
rational data on the reader's cell. -/
theorem cauchyFrameAt_cauchyFrame (K : Type*) [Field K] (ts : List (ℚ × ℕ × ℚ)) (g : FrameGeometry)
    (x : K) (n : ℕ) :
    (cauchyFrame ts g.toParams).cauchyFrameAt K x n =
      some (frameOfCell (RatData.ofTerms ts) x (g.cell n).1 (g.cell n).2 g.I) := by
  simp [PointForm.cauchyFrameAt, cauchyTerms_cauchyFrame, cauchyGeometry_cauchyFrame]

/-- **End-to-end correctness for the Cauchy kind (C5)**: for a Cauchy scheme whose geometry is `g`, the frame
read off its compiled point form is `frameOfCell` on the scheme's terms, and the construction form of the node
construction on the Lagrange pair is its Löwner matrix. -/
theorem bridge_correct {K : Type*} [Field K] [CharZero K] (S : CauchyScheme) (g : FrameGeometry)
    (hg : S.geometry = g.toParams) (x : K) (n : ℕ) :
    ∃ F : CauchyFrame K, S.compile.cauchyFrameAt K x n = some F ∧
      F = frameOfCell (RatData.ofTerms S.terms) x (g.cell n).1 (g.cell n).2 g.I ∧
      F.R ∩ F.C = coreSet (g.cell n).1 g.I ∧
      ∀ r s, F.nodeConstruction.form (F.lagrR r * F.lagrC s) = F.lowner r s := by
  refine ⟨frameOfCell (RatData.ofTerms S.terms) x (g.cell n).1 (g.cell n).2 g.I, ?_, rfl,
    frameOfCell_RC _ _ _ _ _, fun r s => CauchyFrame.nodeConstruction_form_lagr _ r s⟩
  rw [CauchyScheme.compile, hg]
  exact cauchyFrameAt_cauchyFrame K S.terms g x n

end

end CatalanCore.Uniform.Content.Generic.HOL
