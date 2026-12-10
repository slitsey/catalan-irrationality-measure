module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineRawWindow
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.List.Forall2
public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineRawBounds
public import Mathlib.Data.Fintype.Pi
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedPlaneReference
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateComparison
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineRawWindow
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineFormula

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fin.Tuple.Basic

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineActualScale
public import CatalanCore.Uniform.Content.Generic.UR.LownerAffinePrefixSound
public import CatalanCore.Uniform.Content.Generic.UR.LownerHurwitzPrefixSound
public import CatalanCore.Uniform.Content.Generic.UR.ArmWindowScale
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffinePrefixSound
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineWindowNative
import all CatalanCore.Uniform.Content.Generic.UR.ArmWindowScale

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR
open HOL LownerAffinePoly GuardedDensity MeasureTheory
open scoped BigOperators

-- kernel-ok: every polynomial/matrix below is a noncomputable proof-side exception certificate, never an evaluated generator.
private noncomputable def au_poly (p : Normal) : Polynomial ℚ :=
  p.poly.map (Int.castRingHom ℚ)

-- kernel-ok: proof-only bordered source matrix.
private noncomputable def au_border (A : LownerJointFrame Normal) :
    Matrix (Fin (A.rows.length+2)) (Fin (A.columns.length+2)) (Polynomial ℚ) :=
  fun i j =>
    if hi : i.val<A.rows.length then
      let row := A.rows.get ⟨i.val,hi⟩
      if _hj : j.val<A.columns.length then au_poly ((row.entries[j.val]?).getD 0)
      else if j.val=A.columns.length then au_poly row.load.1 else au_poly row.load.2
    else if hj : j.val<A.columns.length then
      let col := A.columns.get ⟨j.val,hj⟩
      if i.val=A.rows.length then au_poly col.1 else au_poly col.2
    else 0

-- kernel-ok: all finite minors are used only to specify a mathematical exceptional set.
private noncomputable def au_minors {r c : ℕ}
    (B : Matrix (Fin r) (Fin c) (Polynomial ℚ)) : Finset (Polynomial ℚ) :=
  by
    classical
    exact (Finset.range (min r c+1)).biUnion fun n =>
      ((Finset.univ : Finset ((Fin n ↪ Fin r) × (Fin n ↪ Fin c))).filter fun e =>
        StrictMono e.1 ∧ StrictMono e.2).image fun e => (B.submatrix e.1 e.2).det

-- kernel-ok: proof-only finite source pool; no kernel evaluation of this definition.
private noncomputable def au_minorPool (A : TranslatedArmAffineDesign) : Finset (Polynomial ℚ) := by
  classical
  exact
    {0,1} ∪ A.modes.toFinset.biUnion (fun M =>
      (lownerArmUnits A.shifts).toFinset.biUnion (fun u =>
        let a := lownerAffineClass A M u
        let g := a.geometry
        (lownerLiveIndices g.lowerEnd g.upperEnd g.cuts []).toFinset.biUnion (fun i =>
          i.groups.windows.toFinset.biUnion (fun w =>
            au_minors (au_border (affineRawWindowFrame a i w))))))

-- kernel-ok: proof-only collected weight polynomial.
private noncomputable def au_weight (a b : ℚ) : Polynomial ℚ :=
  Polynomial.C a + Polynomial.C b * Polynomial.X

-- kernel-ok: proof-only finite weight pool.
private noncomputable def au_weights (A : TranslatedArmAffineDesign) : Finset (Polynomial ℚ) :=
  (A.collectedTerms.map fun t => au_weight t.2.2.1 t.2.2.2).toFinset

-- kernel-ok: proof-only cross-key projective-incidence certificate.
private noncomputable def au_cross (P : Finset (Polynomial ℚ)) : Finset (Polynomial ℚ) :=
  P.biUnion fun p => P.biUnion fun p' => P.biUnion fun q =>
    P.image fun q' => p*q'-p'*q

-- kernel-ok: proof-only polynomial exception pool.
private noncomputable def au_pool (A : TranslatedArmAffineDesign) : Finset (Polynomial ℚ) :=
  (au_minorPool A ∪ au_weights A) ∪ au_cross (au_minorPool A)

noncomputable def translatedAffineExceptionalSlopes (A : TranslatedArmAffineDesign) : Finset ℚ :=
  (au_pool A).biUnion fun p => if p=0 then ∅ else p.roots.toFinset

private theorem au_eval_ne_zero (A : TranslatedArmAffineDesign) (t : ℚ)
    (ht : t∉translatedAffineExceptionalSlopes A) (p : Polynomial ℚ) (hp : p∈au_pool A) (hne : p≠0) :
    p.eval t≠0 := by
  intro hz
  apply ht
  apply Finset.mem_biUnion.mpr
  refine ⟨p,hp,?_⟩
  rw [if_neg hne]
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hz)

private theorem au_weight_ne_zero (a b : ℚ) (h : (a,b)≠(0,0)) : au_weight a b≠0 := by
  intro hz
  have ha : a=0 := by
    have h0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) hz
    simpa [au_weight] using h0
  have hb : b=0 := by
    have h1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) hz
    simpa [au_weight] using h1
  exact h (Prod.ext ha hb)

private theorem au_preservesSupport (A : TranslatedArmAffineDesign) (t : ℚ)
    (ht : t∉translatedAffineExceptionalSlopes A) : A.PreservesSupport t := by
  intro term hterm
  have hpair : term.2.2≠(0,0) := by
    unfold TranslatedArmAffineDesign.collectedTerms at hterm
    exact bne_iff_ne.mp (List.mem_filter.mp hterm).2
  have hp : au_weight term.2.2.1 term.2.2.2∈au_pool A := by
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨term,hterm,rfl⟩)
  have hev := au_eval_ne_zero A t ht _ hp (au_weight_ne_zero _ _ hpair)
  simpa [au_weight] using hev

private noncomputable def au_representative (A : TranslatedArmAffineDesign) : ℚ :=
  1+∑ t ∈ translatedAffineExceptionalSlopes A, |t|

private theorem au_representative_good (A : TranslatedArmAffineDesign) :
    au_representative A∉translatedAffineExceptionalSlopes A := by
  intro hmem
  have hle : |au_representative A|≤∑ t ∈ translatedAffineExceptionalSlopes A, |t| :=
    Finset.single_le_sum (fun t _ => abs_nonneg t) hmem
  have hself := le_abs_self (au_representative A)
  unfold au_representative at hself hle
  linarith


private theorem au_mode_simple (D : TranslatedArmDesign) (hOrder : armHigherOrder D=1)
    (M : TranslatedArmMode) (u : ℕ) :
    translatedClosedModeTemplate D M u=translatedCountedTemplate D M u := by
  have hs : closedStructured D=false := by
    simp [closedStructured,armHigherStructuredSupport,hOrder]
  have he : closedEntryPresent D M=false := by
    simp [closedEntryPresent,hOrder]
  simp only [translatedClosedModeTemplate,closedPivotLeaves,closedUnitLeaves,closedUnitPresent,
    closedScalar,hs,he,
    Bool.false_and,Bool.false_eq_true,ite_false,List.nil_append,List.foldl_nil]

/- The following min/decoded congruence is the proof pattern of the peer's
   TranslatedPlaneTemplateUniform slopeMinFoldCont/slopeDecodedCont, generalized
   here to pointwise mode equality instead of higher-order syntactic scaling. -/
private theorem au_minFold_cont (xs : List GExpr) (E : GExpr) (x : ℝ) :
    (xs.foldl GExpr.min E).cont x =
      xs.foldl (fun a F => min a (F.cont x)) (E.cont x) := by
  induction xs generalizing E with
  | nil => rfl
  | cons F Fs ih =>
    simpa only [List.foldl_cons,GExpr.cont,GExpr.contAt] using ih (.min E F)

private theorem au_decoded_cont {D E : TranslatedArmDesign}
    (hModes : E.modes=D.modes)
    (hMode : ∀ M u x, (translatedClosedModeTemplate E M u).cont x=
      (translatedClosedModeTemplate D M u).cont x)
    (u : ℕ) (x : ℝ) : (closedDecoded E u).cont x=(closedDecoded D u).cont x := by
  have hm (M : TranslatedArmMode) :
      (closedModeWithOffset E M u).cont x=(closedModeWithOffset D M u).cont x := by
    simpa only [closedModeWithOffset,GExpr.cont,GExpr.contAt,Coeff.eval,ICoeff.eval,
      Rat.cast_zero,zero_mul,add_zero] using hMode M u x
  cases hD : D.modes with
  | nil =>
    have hE : E.modes=[] := hModes.trans hD
    simp only [closedDecoded,hD,hE,List.map_nil]
  | cons M Ms =>
    have hE : E.modes=M::Ms := hModes.trans hD
    simp only [closedDecoded,hD,hE,List.map_cons]
    rw [au_minFold_cont,au_minFold_cont]
    simp only [List.foldl_map,Function.comp_def,hm]

private theorem au_template_cont_of_counted {D E : TranslatedArmDesign}
    (hD : D.Covers) (hE : E.Covers) (hModes : E.modes=D.modes)
    (hOrderD : armHigherOrder D=1) (hOrderE : armHigherOrder E=1)
    (hCounted : ∀ M u x, (translatedCountedTemplate E M u).cont x=
      (translatedCountedTemplate D M u).cont x)
    (u : ℕ) (x : ℝ) :
    (translatedClosedTemplate E.compile u).cont x=(translatedClosedTemplate D.compile u).cont x := by
  have hm (M : TranslatedArmMode) (v : ℕ) (y : ℝ) :
      (translatedClosedModeTemplate E.canonical M v).cont y=
      (translatedClosedModeTemplate D.canonical M v).cont y := by
    rw [finalCanonical_mode,finalCanonical_mode,au_mode_simple E hOrderE,
      au_mode_simple D hOrderD]
    exact hCounted M v y
  have hd := au_decoded_cont (D:=D.canonical) (E:=E.canonical) hModes hm u x
  simp only [translatedClosedTemplate,translatedDesignOfPoint?_compile E hE,
    translatedDesignOfPoint?_compile D hD]
  simpa only [GExpr.cont,GExpr.contAt,closedZero,closedLine,Coeff.eval,ICoeff.eval,
    Rat.cast_zero,zero_mul,zero_add,add_zero,ite_self] using hd

private theorem au_template_value_of_counted {D E : TranslatedArmDesign}
    (hD : D.Covers) (hE : E.Covers) (hModes : E.modes=D.modes)
    (hShifts : E.shifts=D.shifts)
    (hOrderD : armHigherOrder D=1) (hOrderE : armHigherOrder E=1)
    (hCounted : ∀ M u x, (translatedCountedTemplate E M u).cont x=
      (translatedCountedTemplate D M u).cont x) :
    translatedPlaneTemplateValue translatedType.template E=
      translatedPlaneTemplateValue translatedType.template D := by
  change translatedPlaneTemplateValue translatedClosedTemplate E=
    translatedPlaneTemplateValue translatedClosedTemplate D
  have hc : armConductor E=armConductor D := by simp only [armConductor,hShifts]
  unfold translatedPlaneTemplateValue
  rw [hc]
  apply congrArg (fun v : ℝ => ((armConductor D).totient : ℝ)⁻¹*v)
  apply Finset.sum_congr rfl
  intro u hu
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x =>
    au_template_cont_of_counted hD hE hModes hOrderD hOrderE hCounted u x)

open Matrix Submodule

private theorem au_rank_minor {K : Type*} [Field K] {r c : ℕ}
    (B : Matrix (Fin r) (Fin c) K) :
    ∃ (rows : Fin B.rank ↪ Fin r) (cols : Fin B.rank ↪ Fin c),
      (B.submatrix rows cols).det≠0 := by
  classical
  obtain ⟨ι,i,hi,hSpan,hLI⟩ := exists_linearIndependent' K B.row
  letI : Finite ι := Finite.of_injective i hi
  letI : Fintype ι := Fintype.ofFinite ι
  let C := B.submatrix i id
  have hCrank : C.rank=Fintype.card ι :=
    (show LinearIndependent K C.row from hLI).rank_matrix
  have hCard : Fintype.card ι=B.rank := by
    calc
      Fintype.card ι=Module.finrank K (span K (Set.range (B.row ∘ i))) :=
        (finrank_span_eq_card hLI).symm
      _ = B.rank := by rw [hSpan,Matrix.finrank_span_range_row]
  obtain ⟨κ,j,hj,hSpan2,hLI2⟩ := exists_linearIndependent' K C.col
  letI : Finite κ := Finite.of_injective j hj
  letI : Fintype κ := Fintype.ofFinite κ
  have hCard2 : Fintype.card κ=C.rank := by
    calc
      Fintype.card κ=Module.finrank K (span K (Set.range (C.col ∘ j))) :=
        (finrank_span_eq_card hLI2).symm
      _ = C.rank := by rw [hSpan2,Matrix.finrank_span_range_col]
  let e : ι ≃ κ := Fintype.equivOfCardEq (hCard2.trans hCrank).symm
  let N := C.submatrix id (fun x => j (e x))
  have hNLI : LinearIndependent K N.col := by
    change LinearIndependent K ((C.col ∘ j) ∘ e)
    exact hLI2.comp e e.injective
  have hD : N.det≠0 :=
    ((Matrix.isUnit_iff_isUnit_det N).mp
      (Matrix.linearIndependent_col_iff_isUnit.mp hNLI)).ne_zero
  let eFin : Fin B.rank ≃ ι := (Fintype.equivFinOfCardEq hCard).symm
  let rows : Fin B.rank ↪ Fin r := ⟨fun x => i (eFin x),hi.comp eFin.injective⟩
  let cols : Fin B.rank ↪ Fin c :=
    ⟨fun x => j (e (eFin x)),hj.comp (e.injective.comp eFin.injective)⟩
  refine ⟨rows,cols,?_⟩
  change (N.submatrix eFin eFin).det≠0
  rwa [Matrix.det_submatrix_equiv_self]

private theorem au_rank_eq_of_minor_zeros {K L : Type*} [Field K] [Field L] {r c : ℕ}
    (B : Matrix (Fin r) (Fin c) K) (C : Matrix (Fin r) (Fin c) L)
    (h : ∀ (n : ℕ) (rows : Fin n ↪ Fin r) (cols : Fin n ↪ Fin c),
      (B.submatrix rows cols).det=0 ↔ (C.submatrix rows cols).det=0) :
    B.rank=C.rank := by
  apply Nat.le_antisymm
  · obtain ⟨rows,cols,hb⟩ := au_rank_minor B
    have hc : (C.submatrix rows cols).det≠0 := fun hz => hb ((h _ rows cols).mpr hz)
    have hr : (C.submatrix rows cols).rank=B.rank := by
      simpa using Matrix.rank_of_det_ne_zero hc
    rw [← hr]
    exact Matrix.rank_submatrix_le C rows cols
  · obtain ⟨rows,cols,hc⟩ := au_rank_minor C
    have hb : (B.submatrix rows cols).det≠0 := fun hz => hc ((h _ rows cols).mp hz)
    have hr : (B.submatrix rows cols).rank=C.rank := by
      simpa using Matrix.rank_of_det_ne_zero hb
    rw [← hr]
    exact Matrix.rank_submatrix_le B rows cols

private theorem au_border_det {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (a b : Fin n → K) (c : K) (hA : A.det≠0) :
    (Matrix.fromBlocks A (Matrix.of fun i (_ : Fin 1) => b i)
      (Matrix.of fun (_ : Fin 1) j => a j) (Matrix.of fun (_ _ : Fin 1) => c)).det =
      A.det*(c-a ⬝ᵥ (A⁻¹ *ᵥ b)) := by
  classical
  letI : Invertible A.det := invertibleOfNonzero hA
  letI : Invertible A := Matrix.invertibleOfDetInvertible A
  rw [Matrix.det_fromBlocks₁₁]
  simp only [Matrix.det_fin_one,Matrix.sub_apply,Matrix.mul_apply,
    Matrix.invOf_eq_nonsing_inv,Matrix.of_apply]
  congr 2
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]


private theorem au_sort_embedding {n r : ℕ} (e : Fin n ↪ Fin r) :
    ∃ (f : Fin n ↪ Fin r), StrictMono f ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ i, e i=f (σ i) := by
  classical
  let S := Finset.univ.map e
  have hcard : S.card=n := by simp [S]
  let o := S.orderIsoOfFin hcard
  let f := S.orderEmbOfFin hcard
  let erange : Fin n ≃ S := Equiv.ofBijective
    (fun i => ⟨e i,Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩)
    ⟨fun i j h => e.injective (congrArg Subtype.val h),
      fun y => by
        obtain ⟨i,hi,he⟩ := Finset.mem_map.mp y.property
        exact ⟨i,Subtype.ext he⟩⟩
  let σ := erange.trans o.toEquiv.symm
  refine ⟨f.toEmbedding,f.strictMono,σ,?_⟩
  intro i
  change e i=(o (o.symm (erange i))).val
  exact (congrArg Subtype.val (o.apply_symm_apply (erange i))).symm

private theorem au_det_perms_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (σ τ : Equiv.Perm (Fin n)) :
    (B.submatrix σ τ).det=0 ↔ B.det=0 := by
  have he : B.submatrix σ τ=(B.submatrix id τ).submatrix σ id := rfl
  rw [he,Matrix.det_permute,Matrix.det_permute']
  have hs : IsUnit (((Equiv.Perm.sign σ : ℤ)) : R) :=
    (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom R)
  have ht : IsUnit (((Equiv.Perm.sign τ : ℤ)) : R) :=
    (Equiv.Perm.sign τ).isUnit.map (Int.castRingHom R)
  simp only [mul_eq_zero,hs.ne_zero,ht.ne_zero,false_or]

private theorem au_minor_sorted_zero {R : Type*} [CommRing R] [IsDomain R]
    {n r c : ℕ} (B : Matrix (Fin r) (Fin c) R)
    (e er : Fin n ↪ Fin r) (f fc : Fin n ↪ Fin c)
    (σ τ : Equiv.Perm (Fin n))
    (he : ∀ i, e i=er (σ i)) (hf : ∀ i, f i=fc (τ i)) :
    (B.submatrix e f).det=0 ↔ (B.submatrix er fc).det=0 := by
  have hM : B.submatrix e f=(B.submatrix er fc).submatrix σ τ := by
    ext i j
    simp only [Matrix.submatrix_apply,he i,hf j]
  rw [hM,au_det_perms_zero]


private theorem au_eval_zero_iff (A : TranslatedArmAffineDesign) (t : ℚ)
    (ht : t∉translatedAffineExceptionalSlopes A) (p : Polynomial ℚ) (hp : p∈au_pool A) :
    p.eval t=0 ↔ p=0 := by
  constructor
  · intro hz
    by_contra hne
    exact au_eval_ne_zero A t ht p hp hne hz
  · rintro rfl
    simp

private theorem au_fold_union_mem {α β : Type*} [DecidableEq β]
    (xs : List α) (f : α → Finset β) (seed : Finset β)
    (a : α) (ha : a∈xs) (b : β) (hb : b∈f a) :
    b∈xs.foldr (fun x acc => f x ∪ acc) seed := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change b∈f x ∪ xs.foldr (fun x acc => f x ∪ acc) seed
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Finset.mem_union_left _ hb
    · exact Finset.mem_union_right _ (ih ha)

private theorem au_key_minor_mem (A : TranslatedArmAffineDesign)
    (M : TranslatedArmMode) (hM : M∈A.modes) (u : ℕ) (hu : u∈lownerArmUnits A.shifts)
    (i : LownerFormulaIndex)
    (hi : i∈lownerLiveIndices (lownerAffineClass A M u).geometry.lowerEnd
      (lownerAffineClass A M u).geometry.upperEnd (lownerAffineClass A M u).geometry.cuts [])
    (w : LownerFormulaWindow) (hw : w∈i.groups.windows)
    (p : Polynomial ℚ) (hp : p∈au_minors (au_border
      (affineRawWindowFrame (lownerAffineClass A M u) i w))) : p∈au_minorPool A := by
  classical
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  refine ⟨M,List.mem_toFinset.mpr hM,?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨u,List.mem_toFinset.mpr hu,?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨i,List.mem_toFinset.mpr hi,?_⟩
  exact Finset.mem_biUnion.mpr ⟨w,List.mem_toFinset.mpr hw,hp⟩

private theorem au_minor_mem {r c n : ℕ} (B : Matrix (Fin r) (Fin c) (Polynomial ℚ))
    (hn : n≤min r c) (er : Fin n ↪ Fin r) (ec : Fin n ↪ Fin c)
    (hr : StrictMono er) (hc : StrictMono ec) : (B.submatrix er ec).det∈au_minors B := by
  classical
  unfold au_minors
  apply Finset.mem_biUnion.mpr
  refine ⟨n,Finset.mem_range.mpr (by omega),?_⟩
  exact Finset.mem_image.mpr ⟨(er,ec),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨hr,hc⟩⟩,rfl⟩

private theorem au_eval_minor {r c n : ℕ} (B : Matrix (Fin r) (Fin c) (Polynomial ℚ))
    (rows : Fin n → Fin r) (cols : Fin n → Fin c) (t : ℚ) :
    ((B.map (Polynomial.evalRingHom t)).submatrix rows cols).det=
      ((B.submatrix rows cols).det).eval t :=
  ((Polynomial.evalRingHom t).map_det_submatrix B rows cols).symm

private theorem au_matrix_minor_zeros (A : TranslatedArmAffineDesign)
    {r c : ℕ} (B : Matrix (Fin r) (Fin c) (Polynomial ℚ))
    (hB : au_minors B⊆au_minorPool A) (t t0 : ℚ)
    (ht : t∉translatedAffineExceptionalSlopes A) (ht0 : t0∉translatedAffineExceptionalSlopes A)
    (n : ℕ) (rows : Fin n ↪ Fin r) (cols : Fin n ↪ Fin c) :
    ((B.map (Polynomial.evalRingHom t)).submatrix rows cols).det=0 ↔
      ((B.map (Polynomial.evalRingHom t0)).submatrix rows cols).det=0 := by
  obtain ⟨er,her,σ,he⟩ := au_sort_embedding rows
  obtain ⟨ec,hec,τ,hf⟩ := au_sort_embedding cols
  have hn : n≤min r c := le_min
    (by simpa using Fintype.card_le_of_injective rows rows.injective)
    (by simpa using Fintype.card_le_of_injective cols cols.injective)
  have hp : (B.submatrix er ec).det∈au_pool A :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (hB (au_minor_mem B hn er ec her hec)))
  calc
    _ ↔ ((B.map (Polynomial.evalRingHom t)).submatrix er ec).det=0 :=
      au_minor_sorted_zero _ rows er cols ec σ τ he hf
    _ ↔ ((B.submatrix er ec).det).eval t=0 := by rw [au_eval_minor]
    _ ↔ (B.submatrix er ec).det=0 := au_eval_zero_iff A t ht _ hp
    _ ↔ ((B.submatrix er ec).det).eval t0=0 := (au_eval_zero_iff A t0 ht0 _ hp).symm
    _ ↔ ((B.map (Polynomial.evalRingHom t0)).submatrix er ec).det=0 := by rw [au_eval_minor]
    _ ↔ _ := (au_minor_sorted_zero _ rows er cols ec σ τ he hf).symm

private theorem au_matrix_subrank (A : TranslatedArmAffineDesign)
    {r c m n : ℕ} (B : Matrix (Fin r) (Fin c) (Polynomial ℚ))
    (hB : au_minors B⊆au_minorPool A) (rows : Fin m ↪ Fin r) (cols : Fin n ↪ Fin c)
    (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) :
    ((B.map (Polynomial.evalRingHom t)).submatrix rows cols).rank=
      ((B.map (Polynomial.evalRingHom t0)).submatrix rows cols).rank := by
  apply au_rank_eq_of_minor_zeros
  intro d er ec
  simpa only [Matrix.submatrix_submatrix,Function.Embedding.coe_trans] using
    au_matrix_minor_zeros A B hB t t0 ht ht0 d (er.trans rows) (ec.trans cols)

private def au_loadFunctional {c : Type*} [Fintype c]
    (load : c → ℚ × ℚ) (z : ℚ) : (c → ℚ) →ₗ[ℚ] ℚ where
  toFun x := (∑ i, (load i).2*x i)-z*(∑ i, (load i).1*x i)
  map_add' x y := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    have hv (i : c) : (load i).2*(a*x i)=a*((load i).2*x i) := by ring
    have hm (i : c) : (load i).1*(a*x i)=a*((load i).1*x i) := by ring
    simp only [hv,hm,← Finset.mul_sum]
    ring

private def au_heldSpace {r c : Type*} [Fintype c]
    (B : Matrix r c ℚ) (load : c → ℚ × ℚ) (z : ℚ) : Submodule ℚ (c → ℚ) :=
  B.mulVecLin.ker ⊓ (au_loadFunctional load z).ker

private theorem au_load_restrict_zero_iff {r c : Type*} [Fintype c]
    (B : Matrix r c ℚ) (load : c → ℚ × ℚ) (z : ℚ) {d : ℕ}
    (e : (Fin d → ℚ) ≃ₗ[ℚ] B.mulVecLin.ker) :
    (au_loadFunctional load z).comp B.mulVecLin.ker.subtype=0 ↔
      ∀ m ∈ lownerJointKernelMomentsField B load e, m.2=z*m.1 := by
  classical
  let L := (au_loadFunctional load z).comp B.mulVecLin.ker.subtype
  have htest (i : Fin d) : L (e (Pi.single i 1))=0 ↔
      (fun j => (load j).2) ⬝ᵥ (e (Pi.single i 1)).val=
        z*((fun j => (load j).1) ⬝ᵥ (e (Pi.single i 1)).val) := by
    change (_-z*_)=0 ↔ _=z*_
    exact sub_eq_zero
  constructor
  · intro h m hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    simpa only [dotProduct] using (htest i).mp (by rw [show L=0 from h,LinearMap.zero_apply])
  · intro h
    let b := (Pi.basisFun ℚ (Fin d)).map e
    apply b.ext
    intro i
    have ht := h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have hi := (htest i).mpr (by simpa only [dotProduct] using ht)
    simpa only [b,Module.Basis.map_apply,Pi.basisFun_apply,LinearMap.zero_apply] using hi

private theorem au_side_held_finrank {r c : Type*} [Fintype c]
    (B : Matrix r c ℚ) (load : c → ℚ × ℚ) (z : ℚ) {d : ℕ}
    (e : (Fin d → ℚ) ≃ₗ[ℚ] B.mulVecLin.ker) (early : ℕ) :
    (⟨lownerJointKernelMomentsField B load e,early⟩ : LownerArmSide).held z=
      Module.finrank ℚ (au_heldSpace B load z) := by
  classical
  let W := au_heldSpace B load z
  let L := (au_loadFunctional load z).comp B.mulVecLin.ker.subtype
  have hW : W≤B.mulVecLin.ker := inf_le_left
  have hKer : W.comap B.mulVecLin.ker.subtype=L.ker := by
    ext x
    simp [W,L,au_heldSpace,x.property]
  have hDim := (Submodule.comapSubtypeEquivOfLe hW).finrank_eq
  rw [hKer] at hDim
  have hSize : Module.finrank ℚ B.mulVecLin.ker=d := by
    rw [← e.finrank_eq,Module.finrank_pi_fintype]
    simp
  have hDrop := L.finrank_range_add_finrank_ker
  rw [hSize,hDim] at hDrop
  by_cases hL : L=0
  · rw [hL,LinearMap.range_zero,finrank_bot,zero_add] at hDrop
    have hh := (au_load_restrict_zero_iff B load z e).mp hL
    have ha : (lownerJointKernelMomentsField B load e).any
        (fun m => m.2!=z*m.1)=false := by
      apply List.any_eq_false.mpr
      intro m hm
      simp [hh m hm]
    change _- (if _ then 1 else 0)=_
    rw [ha]
    simpa only [Bool.false_eq_true,ite_false,Nat.sub_zero,
      lownerJointKernelMoments_lengthField] using hDrop.symm
  · have hOnto : Function.Surjective L := by
      obtain ⟨a,ha⟩ : ∃ a, L a≠0 := by
        by_contra! h
        exact hL (LinearMap.ext h)
      intro y
      refine ⟨(y/L a) • a,?_⟩
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ha]
    rw [LinearMap.range_eq_top.mpr hOnto,finrank_top,Module.finrank_self] at hDrop
    have hh : ¬∀ m ∈ lownerJointKernelMomentsField B load e, m.2=z*m.1 :=
      mt (au_load_restrict_zero_iff B load z e).mpr hL
    push_neg at hh
    obtain ⟨m,hm,hneq⟩ := hh
    have ha : (lownerJointKernelMomentsField B load e).any
        (fun m => m.2!=z*m.1)=true :=
      List.any_eq_true.mpr ⟨m,hm,bne_iff_ne.mpr hneq⟩
    change _- (if _ then 1 else 0)=_
    rw [ha]
    simp only [ite_true,lownerJointKernelMoments_lengthField]
    change 1 + Module.finrank ℚ (au_heldSpace B load z) = d at hDrop
    omega

private theorem au_side_level_iff (s : LownerArmSide) (z : ℚ) :
    s.level=some z ↔ (∃ m∈s.moments, m.1≠0) ∧ ∀ m∈s.moments, m.2=z*m.1 := by
  unfold LownerArmSide.level
  cases hf : s.moments.find? (fun m => m.1!=0) with
  | none =>
    simp only [Option.bind_none]
    constructor
    · intro h
      contradiction
    · rintro ⟨⟨m,hm,hmnz⟩,hAll⟩
      have hn := (List.find?_eq_none.mp hf) m hm
      exact False.elim (hn (bne_iff_ne.mpr hmnz))
  | some m =>
    rcases m with ⟨a,b⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hp : ((fun m : ℚ × ℚ => m.1!=0) (a,b))=true := List.find?_some (p := fun m : ℚ × ℚ => m.1!=0) (a := (a,b)) hf
    have hanz : a≠0 := bne_iff_ne.mp hp
    change (if s.moments.all (fun m => m.2==(b/a)*m.1) then some (b/a) else none)=some z ↔ _
    constructor
    · intro h
      split at h
      · rename_i hall
        have hz : b/a=z := Option.some.inj h
        refine ⟨⟨(a,b),hmem,hanz⟩,?_⟩
        intro m hm
        have hh := List.all_eq_true.mp hall m hm
        simpa only [hz,beq_iff_eq] using hh
      · contradiction
    · rintro ⟨_,hAll⟩
      have hz : b/a=z := (div_eq_iff hanz).mpr (hAll (a,b) hmem)
      have hall : s.moments.all (fun m => m.2==(b/a)*m.1)=true := by
        apply List.all_eq_true.mpr
        intro m hm
        exact beq_iff_eq.mpr (by rw [hz]; exact hAll m hm)
      rw [hall]
      simp only [ite_true,hz]

private def au_augment {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℚ)
    (load : Fin c → ℚ × ℚ) (z : ℚ) : Matrix (Fin (r+1)) (Fin c) ℚ :=
  Matrix.of (fun i j => Fin.snoc (α := fun _ : Fin (r+1) => ℚ) (fun k => B k j) ((load j).2-z*(load j).1) i)

private theorem au_augment_ker {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℚ)
    (load : Fin c → ℚ × ℚ) (z : ℚ) :
    (au_augment B load z).mulVecLin.ker=au_heldSpace B load z := by
  ext x
  change ((au_augment B load z).mulVec x=0) ↔ B.mulVec x=0 ∧ au_loadFunctional load z x=0
  have hload : (au_augment B load z).mulVec x (Fin.last r)=au_loadFunctional load z x := by
    simp [au_augment,Matrix.of_apply,Matrix.mulVec,dotProduct,Fin.snoc,au_loadFunctional,
      LinearMap.coe_mk,AddHom.coe_mk,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]
  have hrows (i : Fin r) : (au_augment B load z).mulVec x i.castSucc=B.mulVec x i := by
    simp [au_augment,Matrix.of_apply,Matrix.mulVec,dotProduct,Fin.snoc]
  constructor
  · intro h
    constructor
    · funext i
      simpa only [hrows,Pi.zero_apply] using congrFun h i.castSucc
    · simpa only [hload,Pi.zero_apply] using congrFun h (Fin.last r)
  · rintro ⟨hB,hL⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [hload,Pi.zero_apply] using hL
    · simpa only [hrows,Pi.zero_apply] using congrFun hB j

private theorem au_side_held_rank {r c d : ℕ} (B : Matrix (Fin r) (Fin c) ℚ)
    (load : Fin c → ℚ × ℚ) (z : ℚ)
    (e : (Fin d → ℚ) ≃ₗ[ℚ] B.mulVecLin.ker) (early : ℕ) :
    (⟨lownerJointKernelMomentsField B load e,early⟩ : LownerArmSide).held z=
      c-(au_augment B load z).rank := by
  rw [au_side_held_finrank,← au_augment_ker]
  have hd := (au_augment B load z).mulVecLin.finrank_range_add_finrank_ker
  simp only [Matrix.finrank_range_mulVecLin,Module.finrank_pi_fintype,Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hd
  omega

private theorem au_augment_rank_eq_iff {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℚ)
    (load : Fin c → ℚ × ℚ) (z : ℚ) :
    (au_augment B load z).rank=B.rank ↔
      (au_loadFunctional load z).comp B.mulVecLin.ker.subtype=0 := by
  have hB := B.mulVecLin.finrank_range_add_finrank_ker
  have hC := (au_augment B load z).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at hB hC
  rw [au_augment_ker] at hC
  have hle : au_heldSpace B load z≤B.mulVecLin.ker := inf_le_left
  have hzero : (au_heldSpace B load z=B.mulVecLin.ker) ↔
      (au_loadFunctional load z).comp B.mulVecLin.ker.subtype=0 := by
    constructor
    · intro h
      apply LinearMap.ext
      intro x
      have hx : x.val∈au_heldSpace B load z := by rw [h]; exact x.property
      exact hx.2
    · intro h
      apply le_antisymm hle
      intro x hx
      refine ⟨hx,?_⟩
      exact congrArg (fun f : B.mulVecLin.ker →ₗ[ℚ] ℚ => f ⟨x,hx⟩) h
  constructor
  · intro h
    apply hzero.mp
    apply Submodule.eq_of_le_of_finrank_eq hle
    omega
  · intro h
    have hk := hzero.mpr h
    rw [hk] at hC
    omega

private theorem au_side_all_rank {r c d : ℕ} (B : Matrix (Fin r) (Fin c) ℚ)
    (load : Fin c → ℚ × ℚ) (z : ℚ)
    (e : (Fin d → ℚ) ≃ₗ[ℚ] B.mulVecLin.ker) :
    (∀ m∈lownerJointKernelMomentsField B load e, m.2=z*m.1) ↔
      (au_augment B load z).rank=B.rank :=
  (au_load_restrict_zero_iff B load z e).symm.trans (au_augment_rank_eq_iff B load z).symm

private theorem au_side_mass_rank {r c d : ℕ} (B : Matrix (Fin r) (Fin c) ℚ)
    (load : Fin c → ℚ × ℚ)
    (e : (Fin d → ℚ) ≃ₗ[ℚ] B.mulVecLin.ker) :
    (∃ m∈lownerJointKernelMomentsField B load e, m.1≠0) ↔
      (au_augment B (fun j => (0,(load j).1)) 0).rank≠B.rank := by
  have heq : (∀ m∈lownerJointKernelMomentsField B load e, m.1=0) ↔
      (∀ m∈lownerJointKernelMomentsField B (fun j => (0,(load j).1)) e, m.2=0*m.1) := by
    simp only [lownerJointKernelMomentsField,List.mem_ofFn,forall_exists_index,
      forall_apply_eq_imp_iff,zero_mul]
  rw [← not_iff_not,not_exists]
  simp only [not_and,not_not]
  exact heq.trans (au_side_all_rank B (fun j => (0,(load j).1)) 0 e)

private theorem au_side_level_rank {r c d : ℕ} (B : Matrix (Fin r) (Fin c) ℚ)
    (load : Fin c → ℚ × ℚ) (z : ℚ)
    (e : (Fin d → ℚ) ≃ₗ[ℚ] B.mulVecLin.ker) (early : ℕ) :
    (⟨lownerJointKernelMomentsField B load e,early⟩ : LownerArmSide).level=some z ↔
      (au_augment B (fun j => (0,(load j).1)) 0).rank≠B.rank ∧
      (au_augment B load z).rank=B.rank := by
  rw [au_side_level_iff,au_side_mass_rank,au_side_all_rank]

private theorem au_cross_mem (A : TranslatedArmAffineDesign) (p p' q q' : Polynomial ℚ)
    (hp : p∈au_minorPool A) (hp' : p'∈au_minorPool A)
    (hq : q∈au_minorPool A) (hq' : q'∈au_minorPool A) :
    p*q'-p'*q∈au_pool A := by
  classical
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_biUnion.mpr
    ⟨p',hp',Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_image.mpr ⟨q',hq',rfl⟩⟩⟩⟩

private theorem au_ratios_eq_iff (A : TranslatedArmAffineDesign)
    (p p' q q' : Polynomial ℚ)
    (hp : p∈au_minorPool A) (hp' : p'∈au_minorPool A)
    (hq : q∈au_minorPool A) (hq' : q'∈au_minorPool A)
    (hqn : q≠0) (hq'n : q'≠0) (t t0 : ℚ)
    (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) :
    p.eval t/q.eval t=p'.eval t/q'.eval t ↔
      p.eval t0/q.eval t0=p'.eval t0/q'.eval t0 := by
  have hpool (f : Polynomial ℚ) (hf : f∈au_minorPool A) : f∈au_pool A :=
    Finset.mem_union_left _ (Finset.mem_union_left _ hf)
  have hqt := au_eval_ne_zero A t ht q (hpool q hq) hqn
  have hq't := au_eval_ne_zero A t ht q' (hpool q' hq') hq'n
  have hqt0 := au_eval_ne_zero A t0 ht0 q (hpool q hq) hqn
  have hq't0 := au_eval_ne_zero A t0 ht0 q' (hpool q' hq') hq'n
  have hc := au_cross_mem A p p' q q' hp hp' hq hq'
  have hz := (au_eval_zero_iff A t ht _ hc).trans (au_eval_zero_iff A t0 ht0 _ hc).symm
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,sub_eq_zero] at hz
  exact (div_eq_div_iff hqt hq't).trans (hz.trans (div_eq_div_iff hqt0 hq't0).symm)

private def au_specialTerm (T : ℚ) (t : AffineTerm) : LownerHurwitzTerm :=
  ⟨t.label,t.phase,1,t.weight.1+t.weight.2*T⟩

private theorem au_class_terms_specialize (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (T : ℚ) (hT : A.PreservesSupport T) (M : TranslatedArmMode) (u : ℕ) :
    (lownerArmClass (A.specialize T) M u).terms=
      (lownerAffineClass A M u).terms.map (au_specialTerm T) := by
  unfold lownerArmClass lownerAffineClass
  rw [A.specialize_shifts T hT,A.collectedTerms_specialize T hT]
  simp only [List.filterMap_map,List.map_filterMap]
  refine List.filterMap_congr (l:=A.collectedTerms) (l':=A.collectedTerms) rfl ?_
  intro t ht
  have ho : t.2.1=1 := (hA.2.2.2.1 t ht).2.2
  simp only [Function.comp_def,Option.map_map,au_specialTerm,ho]

private theorem au_numeric_prefix_component (label : ℕ) (phase coefficient : ℚ)
    (n j : ℕ) (hj : j≤n) (deriv : Bool) :
    (if deriv then
      ((((⟨label,phase,1,coefficient⟩ : LownerHurwitzTerm).prefix n)[j]?).getD LownerDigit.zero).derivative
      else ((((⟨label,phase,1,coefficient⟩ : LownerHurwitzTerm).prefix n)[j]?).getD LownerDigit.zero).value)=
      ((List.range j).map fun k : ℕ =>
        if deriv then -(coefficient/((k:ℚ)+phase)^2) else coefficient/((k:ℚ)+phase)).sum := by
  rw [(lownerHurwitz_prefix_read ⟨label,phase,1,coefficient⟩ n).2 j hj]
  simp only [Option.getD_some]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  cases deriv
  all_goals
    simp only [Bool.false_eq_true,ite_false,ite_true]
    apply Finset.sum_congr rfl
    intro k hk
    simp [LownerHurwitzTerm.digit,div_eq_mul_inv,pow_two,mul_assoc,add_comm]

private theorem au_prefix_specialize_component (t : AffineTerm) (n d dh j : ℕ)
    (hj : j≤n) (hPhase : 0<t.phase)
    (hWeight : t.weight.1.den∣dh ∧ t.weight.2.den∣dh)
    (hDigits : ∀ k<n, ∀ r, r=1 ∨ r=2 → (t.phase.den*k+t.phase.num.natAbs)^r∣d)
    (T : ℚ) (deriv : Bool) :
    let digit := ((affinePrefix n d dh t)[j]?).getD AffineDigit.zero
    let native := (((au_specialTerm T t).prefix n)[j]?).getD LownerDigit.zero
    (readAffineDigit false deriv digit : ℚ)+(readAffineDigit true deriv digit : ℚ)*T=
      (d:ℚ)*(dh:ℚ)*(if deriv then native.derivative else native.value) := by
  dsimp only
  let P (c : ℚ) := ((List.range j).map fun k : ℕ =>
    if deriv then -(c/((k:ℚ)+t.phase)^2) else c/((k:ℚ)+t.phase)).sum
  have h0 := affinePrefix_scaled t n d dh j hj hPhase hWeight hDigits false deriv
  have h1 := affinePrefix_scaled t n d dh j hj hPhase hWeight hDigits true deriv
  change (readAffineDigit false deriv _ : ℚ)=(d:ℚ)*(dh:ℚ)*P t.weight.1 at h0
  change (readAffineDigit true deriv _ : ℚ)=(d:ℚ)*(dh:ℚ)*P t.weight.2 at h1
  have hn := au_numeric_prefix_component t.label t.phase (t.weight.1+t.weight.2*T) n j hj deriv
  change (if deriv then _ else _)=P (t.weight.1+t.weight.2*T) at hn
  unfold au_specialTerm
  rw [h0,h1,hn]
  have hlin : P (t.weight.1+t.weight.2*T)=P t.weight.1+P t.weight.2*T := by
    unfold P
    have hp : (List.range j).map (fun k : ℕ =>
        if deriv then -((t.weight.1+t.weight.2*T)/((k:ℚ)+t.phase)^2)
        else (t.weight.1+t.weight.2*T)/((k:ℚ)+t.phase))=
      (List.range j).map (fun k : ℕ =>
        (if deriv then -(t.weight.1/((k:ℚ)+t.phase)^2) else t.weight.1/((k:ℚ)+t.phase))+
        (if deriv then -(t.weight.2/((k:ℚ)+t.phase)^2) else t.weight.2/((k:ℚ)+t.phase))*T) := by
      apply List.map_congr_left
      intro k hk
      cases deriv <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> ring
    rw [hp,List.sum_map_add,List.sum_map_mul_right]
  rw [hlin]
  ring

private theorem au_geometry_specialize (A : TranslatedArmAffineDesign)
    (T : ℚ) (hT : A.PreservesSupport T) (M : TranslatedArmMode) (u : ℕ) :
    {lownerArmClass (A.specialize T) M u with terms:=[]} = (lownerAffineClass A M u).geometry := by
  unfold lownerArmClass lownerAffineClass
  rw [A.specialize_shifts T hT]

private def au_evalDigit (T : ℚ) (digit : AffineDigit) : LownerDigit :=
  ⟨(readAffineDigit false false digit : ℚ)+(readAffineDigit true false digit : ℚ)*T,
    (readAffineDigit false true digit : ℚ)+(readAffineDigit true true digit : ℚ)*T⟩

private theorem au_prefix_specialize_digit (t : AffineTerm) (n d dh j : ℕ)
    (hj : j≤n) (hPhase : 0<t.phase)
    (hWeight : t.weight.1.den∣dh ∧ t.weight.2.den∣dh)
    (hDigits : ∀ k<n, ∀ r, r=1 ∨ r=2 → (t.phase.den*k+t.phase.num.natAbs)^r∣d)
    (T : ℚ) :
    au_evalDigit T (((affinePrefix n d dh t)[j]?).getD AffineDigit.zero)=
      armScaleDigit ((d:ℚ)*(dh:ℚ))
        ((((au_specialTerm T t).prefix n)[j]?).getD LownerDigit.zero) := by
  change LownerDigit.mk _ _ = LownerDigit.mk _ _
  congr 1
  · exact au_prefix_specialize_component t n d dh j hj hPhase hWeight hDigits T false
  · exact au_prefix_specialize_component t n d dh j hj hPhase hWeight hDigits T true

private theorem au_det_row_linear {K : Type*} [CommRing K] {n : ℕ}
    (B C : Matrix (Fin n) (Fin n) K) (i : Fin n)
    (h : ∀ j, j≠i → B j=C j) (z : K) :
    (B.updateRow i (B i-z • C i)).det=B.det-z*C.det := by
  have hB : B.updateRow i (B i)=B := by
    ext j k
    by_cases hj : j=i
    · subst j; simp
    · simp [hj]
  have hC : B.updateRow i (C i)=C := by
    ext j k
    by_cases hj : j=i
    · subst j; simp
    · simp only [Matrix.updateRow_ne hj]
      exact congrFun (h j hj) k
  have hr : B i-z • C i=B i+(-z) • C i := by
    simp only [sub_eq_add_neg,neg_smul]
  rw [hr,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,hB,hC]
  ring

private def au_append {K : Type*} {r c : ℕ}
    (B : Matrix (Fin r) (Fin c) K) (v : Fin c → K) : Matrix (Fin (r+1)) (Fin c) K :=
  Matrix.of fun i j => Fin.snoc (α := fun _ : Fin (r+1) => K) (fun k => B k j) (v j) i

private theorem au_append_agree {K : Type*} {r c : ℕ}
    (B : Matrix (Fin r) (Fin c) K) (v w : Fin c → K)
    (i : Fin (r+1)) (hi : i≠Fin.last r) : au_append B v i=au_append B w i := by
  obtain ⟨j,rfl⟩ := Fin.exists_castSucc_eq.mpr hi
  funext k
  simp [au_append,Fin.snoc]

private theorem au_append_minor_linear {K : Type*} [CommRing K] {r c n : ℕ}
    (B : Matrix (Fin r) (Fin c) K) (v w : Fin c → K) (z : K)
    (rows : Fin n ↪ Fin (r+1)) (cols : Fin n ↪ Fin c)
    (k : Fin n) (hk : rows k=Fin.last r) :
    ((au_append B (v-z • w)).submatrix rows cols).det=
      ((au_append B v).submatrix rows cols).det-z*((au_append B w).submatrix rows cols).det := by
  let V := (au_append B v).submatrix rows cols
  let W := (au_append B w).submatrix rows cols
  have hVW : ∀ j, j≠k → V j=W j := by
    intro j hj
    have hn : rows j≠Fin.last r := by
      intro he
      exact hj (rows.injective (he.trans hk.symm))
    funext l
    exact congrFun (au_append_agree B v w (rows j) hn) (cols l)
  have hrow : (au_append B (v-z • w)).submatrix rows cols=V.updateRow k (V k-z • W k) := by
    ext j l
    by_cases hj : j=k
    · subst j
      simp [V,W,Matrix.submatrix_apply,Matrix.updateRow_self,hk,au_append,Fin.snoc]
    · rw [Matrix.updateRow_ne hj]
      have hn : rows j≠Fin.last r := by
        intro he
        exact hj (rows.injective (he.trans hk.symm))
      exact congrFun (au_append_agree B (v-z • w) v (rows j) hn) (cols l)
  rw [hrow]
  exact au_det_row_linear V W k hVW z

private theorem au_fraction_relation_iff (A : TranslatedArmAffineDesign)
    (p p' q q' : Polynomial ℚ)
    (hp : p∈au_minorPool A) (hp' : p'∈au_minorPool A)
    (hq : q∈au_minorPool A) (hq' : q'∈au_minorPool A)
    (hqn : q≠0) (t t0 : ℚ)
    (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) :
    p'.eval t-(p.eval t/q.eval t)*q'.eval t=0 ↔
      p'.eval t0-(p.eval t0/q.eval t0)*q'.eval t0=0 := by
  have hpool : q∈au_pool A := Finset.mem_union_left _ (Finset.mem_union_left _ hq)
  have hqt := au_eval_ne_zero A t ht q hpool hqn
  have hqt0 := au_eval_ne_zero A t0 ht0 q hpool hqn
  have hc := au_cross_mem A p' p q' q hp' hp hq' hq
  have hz := (au_eval_zero_iff A t ht _ hc).trans (au_eval_zero_iff A t0 ht0 _ hc).symm
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,sub_eq_zero] at hz
  have he (a b c d : ℚ) (hc : c≠0) : b-(a/c)*d=0 ↔ b*c=a*d := by
    rw [sub_eq_zero,div_mul_eq_mul_div,eq_div_iff hc]
  exact (he _ _ _ _ hqt).trans (hz.trans (he _ _ _ _ hqt0).symm)

private theorem au_rank_ordered_minor {K : Type*} [Field K] {r c : ℕ}
    (B : Matrix (Fin r) (Fin c) K) :
    ∃ (rows : Fin B.rank ↪ Fin r) (cols : Fin B.rank ↪ Fin c),
      StrictMono rows ∧ StrictMono cols ∧ (B.submatrix rows cols).det≠0 := by
  obtain ⟨e,f,hn⟩ := au_rank_minor B
  obtain ⟨er,her,σ,he⟩ := au_sort_embedding e
  obtain ⟨fc,hfc,τ,hf⟩ := au_sort_embedding f
  exact ⟨er,fc,her,hfc,fun hz => hn ((au_minor_sorted_zero B e er f fc σ τ he hf).mpr hz)⟩

private theorem au_minor_zero_of_rank_lt {K : Type*} [Field K] {r c n : ℕ}
    (B : Matrix (Fin r) (Fin c) K) (rows : Fin n ↪ Fin r) (cols : Fin n ↪ Fin c)
    (hn : B.rank<n) : (B.submatrix rows cols).det=0 := by
  by_contra hd
  have hr : (B.submatrix rows cols).rank=n := by simpa using Matrix.rank_of_det_ne_zero hd
  have hl := Matrix.rank_submatrix_le B rows cols
  omega

private theorem au_rank_le_of_ordered_minors {K : Type*} [Field K] {r c : ℕ}
    (B : Matrix (Fin r) (Fin c) K) (ρ : ℕ)
    (h : ∀ n, ρ<n → ∀ (rows : Fin n ↪ Fin r) (cols : Fin n ↪ Fin c),
      StrictMono rows → StrictMono cols → (B.submatrix rows cols).det=0) : B.rank≤ρ := by
  by_contra! hn
  obtain ⟨rows,cols,hr,hc,hd⟩ := au_rank_ordered_minor B
  exact hd (h B.rank hn rows cols hr hc)

private theorem au_append_no_last_minor_zero {K : Type*} [Field K] {r c n : ℕ}
    (B : Matrix (Fin r) (Fin c) K) (v : Fin c → K)
    (rows : Fin n ↪ Fin (r+1)) (cols : Fin n ↪ Fin c)
    (hNo : ∀ i, rows i≠Fin.last r) (hn : B.rank<n) :
    ((au_append B v).submatrix rows cols).det=0 := by
  have hr (i : Fin n) : (rows i).val<r := Fin.lt_last_iff_ne_last.mpr (hNo i)
  let rr : Fin n ↪ Fin r := ⟨fun i => ⟨(rows i).val,hr i⟩,by
    intro i j he
    exact rows.injective (Fin.ext (congrArg (fun x : Fin r => x.val) he))⟩
  have he : (au_append B v).submatrix rows cols=B.submatrix rr cols := by
    ext i j
    simp [au_append,Matrix.submatrix_apply,Fin.snoc,hr,rr] <;> rfl
  rw [he]
  exact au_minor_zero_of_rank_lt B rr cols hn

private theorem au_append_minor_has_last {K : Type*} [Field K] {r c n : ℕ}
    (B : Matrix (Fin r) (Fin c) K) (v : Fin c → K)
    (rows : Fin n ↪ Fin (r+1)) (cols : Fin n ↪ Fin c)
    (hn : B.rank<n) (hd : ((au_append B v).submatrix rows cols).det≠0) :
    ∃ k, rows k=Fin.last r := by
  by_contra! hNo
  exact hd (au_append_no_last_minor_zero B v rows cols hNo hn)

private theorem au_append_eval {r c : ℕ} (B : Matrix (Fin r) (Fin c) (Polynomial ℚ))
    (v : Fin c → Polynomial ℚ) (t : ℚ) :
    (au_append B v).map (Polynomial.evalRingHom t)=
      au_append (B.map (Polynomial.evalRingHom t)) (fun j => (v j).eval t) := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [au_append,Fin.snoc]
  · simp [au_append,Fin.snoc]

private theorem au_append_mixed_minor {r c n : ℕ}
    (B : Matrix (Fin r) (Fin c) (Polynomial ℚ)) (m v : Fin c → Polynomial ℚ)
    (t z : ℚ) (rows : Fin n ↪ Fin (r+1)) (cols : Fin n ↪ Fin c)
    (k : Fin n) (hk : rows k=Fin.last r) :
    ((au_append (B.map (Polynomial.evalRingHom t))
      (fun j => (v j).eval t-z*(m j).eval t)).submatrix rows cols).det=
      (((au_append B v).submatrix rows cols).det).eval t-
        z*((((au_append B m).submatrix rows cols).det).eval t) := by
  change ((au_append (B.map (Polynomial.evalRingHom t))
    ((fun j => (v j).eval t)-z • (fun j => (m j).eval t))).submatrix rows cols).det=_
  rw [au_append_minor_linear _ _ _ z rows cols k hk,← au_append_eval,← au_append_eval,
    au_eval_minor,au_eval_minor]

private theorem au_append_mixed_minor_transport (A : HOL.TranslatedArmAffineDesign)
    {r c n : ℕ} (B : Matrix (Fin r) (Fin c) (Polynomial ℚ))
    (m v : Fin c → Polynomial ℚ)
    (hm : au_minors (au_append B m)⊆au_minorPool A)
    (hv : au_minors (au_append B v)⊆au_minorPool A)
    (p q : Polynomial ℚ) (hp : p∈au_minorPool A) (hq : q∈au_minorPool A) (hqn : q≠0)
    (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A)
    (rows : Fin n ↪ Fin (r+1)) (cols : Fin n ↪ Fin c)
    (hr : StrictMono rows) (hc : StrictMono cols)
    (k : Fin n) (hk : rows k=Fin.last r) :
    ((au_append (B.map (Polynomial.evalRingHom t))
      (fun j => (v j).eval t-(p.eval t/q.eval t)*(m j).eval t)).submatrix rows cols).det=0 ↔
    ((au_append (B.map (Polynomial.evalRingHom t0))
      (fun j => (v j).eval t0-(p.eval t0/q.eval t0)*(m j).eval t0)).submatrix rows cols).det=0 := by
  have hn : n≤min (r+1) c := le_min
    (by simpa using Fintype.card_le_of_injective rows rows.injective)
    (by simpa using Fintype.card_le_of_injective cols cols.injective)
  rw [au_append_mixed_minor B m v t _ rows cols k hk,
    au_append_mixed_minor B m v t0 _ rows cols k hk]
  exact au_fraction_relation_iff A p _ q _ hp
    (hv (au_minor_mem _ hn rows cols hr hc)) hq (hm (au_minor_mem _ hn rows cols hr hc))
    hqn t t0 ht ht0

private theorem au_append_mixed_rank_le (A : HOL.TranslatedArmAffineDesign)
    {r c : ℕ} (B : Matrix (Fin r) (Fin c) (Polynomial ℚ))
    (m v : Fin c → Polynomial ℚ)
    (hm : au_minors (au_append B m)⊆au_minorPool A)
    (hv : au_minors (au_append B v)⊆au_minorPool A)
    (p q : Polynomial ℚ) (hp : p∈au_minorPool A) (hq : q∈au_minorPool A) (hqn : q≠0)
    (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) (ρ : ℕ)
    (hB : (B.map (Polynomial.evalRingHom t)).rank≤ρ)
    (h0 : (au_append (B.map (Polynomial.evalRingHom t0))
      (fun j => (v j).eval t0-(p.eval t0/q.eval t0)*(m j).eval t0)).rank≤ρ) :
    (au_append (B.map (Polynomial.evalRingHom t))
      (fun j => (v j).eval t-(p.eval t/q.eval t)*(m j).eval t)).rank≤ρ := by
  apply au_rank_le_of_ordered_minors
  intro n hn rows cols hr hc
  by_cases hlast : ∃ k, rows k=Fin.last r
  · obtain ⟨k,hk⟩ := hlast
    exact (au_append_mixed_minor_transport A B m v hm hv p q hp hq hqn t t0 ht ht0
      rows cols hr hc k hk).mpr (au_minor_zero_of_rank_lt _ rows cols (lt_of_le_of_lt h0 hn))
  · exact au_append_no_last_minor_zero _ _ rows cols (by simpa only [not_exists] using hlast)
      (lt_of_le_of_lt hB hn)

private theorem au_append_rank_ge {K : Type*} [Field K] {r c : ℕ}
    (B : Matrix (Fin r) (Fin c) K) (v : Fin c → K) : B.rank≤(au_append B v).rank := by
  have he : B=(au_append B v).submatrix Fin.castSucc id := by
    ext i j
    simp [au_append,Fin.snoc]
  calc
    B.rank=((au_append B v).submatrix Fin.castSucc id).rank := congrArg Matrix.rank he
    _ ≤ (au_append B v).rank := Matrix.rank_submatrix_le _ _ _

private theorem au_level_representation (A : HOL.TranslatedArmAffineDesign)
    {r c : ℕ} (B : Matrix (Fin r) (Fin c) (Polynomial ℚ))
    (m v : Fin c → Polynomial ℚ)
    (hm : au_minors (au_append B m)⊆au_minorPool A)
    (hv : au_minors (au_append B v)⊆au_minorPool A)
    (t0 z0 : ℚ)
    (hmass : (au_append (B.map (Polynomial.evalRingHom t0))
      (fun j => (m j).eval t0)).rank≠(B.map (Polynomial.evalRingHom t0)).rank)
    (hlevel : (au_append (B.map (Polynomial.evalRingHom t0))
      (fun j => (v j).eval t0-z0*(m j).eval t0)).rank=(B.map (Polynomial.evalRingHom t0)).rank) :
    ∃ p q : Polynomial ℚ, p∈au_minorPool A ∧ q∈au_minorPool A ∧ q≠0 ∧ z0=p.eval t0/q.eval t0 := by
  let M := au_append (B.map (Polynomial.evalRingHom t0)) (fun j => (m j).eval t0)
  have hlt : (B.map (Polynomial.evalRingHom t0)).rank<M.rank :=
    lt_of_le_of_ne (au_append_rank_ge _ _) (Ne.symm hmass)
  obtain ⟨rows,cols,hr,hc,hd⟩ := au_rank_ordered_minor M
  obtain ⟨k,hk⟩ := au_append_minor_has_last _ _ rows cols hlt hd
  let p := ((au_append B v).submatrix rows cols).det
  let q := ((au_append B m).submatrix rows cols).det
  have hqeval : q.eval t0≠0 := by
    dsimp only [q]
    rw [← au_eval_minor,au_append_eval]
    exact hd
  have hqn : q≠0 := by
    intro hz
    exact hqeval (by rw [hz]; simp)
  have hzero := au_minor_zero_of_rank_lt
    (au_append (B.map (Polynomial.evalRingHom t0)) (fun j => (v j).eval t0-z0*(m j).eval t0))
    rows cols (hlevel ▸ hlt)
  rw [au_append_mixed_minor B m v t0 z0 rows cols k hk] at hzero
  have hn : M.rank≤min (r+1) c := le_min
    (by simpa using Fintype.card_le_of_injective rows rows.injective)
    (by simpa using Fintype.card_le_of_injective cols cols.injective)
  refine ⟨p,q,hv (au_minor_mem _ hn rows cols hr hc),hm (au_minor_mem _ hn rows cols hr hc),hqn,?_⟩
  apply (eq_div_iff hqeval).mpr
  exact (sub_eq_zero.mp hzero).symm

private theorem au_matrix_rank (A : HOL.TranslatedArmAffineDesign) {r c : ℕ}
    (B : Matrix (Fin r) (Fin c) (Polynomial ℚ)) (hB : au_minors B⊆au_minorPool A)
    (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) :
    (B.map (Polynomial.evalRingHom t)).rank=(B.map (Polynomial.evalRingHom t0)).rank := by
  simpa only [Function.Embedding.coe_refl,Matrix.submatrix_id_id] using au_matrix_subrank A B hB (Function.Embedding.refl _) (Function.Embedding.refl _) t t0 ht ht0

private theorem au_append_mixed_rank_eq (A : HOL.TranslatedArmAffineDesign)
    {r c : ℕ} (B : Matrix (Fin r) (Fin c) (Polynomial ℚ))
    (m v : Fin c → Polynomial ℚ) (hB : au_minors B⊆au_minorPool A)
    (hm : au_minors (au_append B m)⊆au_minorPool A)
    (hv : au_minors (au_append B v)⊆au_minorPool A)
    (p q : Polynomial ℚ) (hp : p∈au_minorPool A) (hq : q∈au_minorPool A) (hqn : q≠0)
    (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) :
    (au_append (B.map (Polynomial.evalRingHom t))
      (fun j => (v j).eval t-(p.eval t/q.eval t)*(m j).eval t)).rank=
    (au_append (B.map (Polynomial.evalRingHom t0))
      (fun j => (v j).eval t0-(p.eval t0/q.eval t0)*(m j).eval t0)).rank := by
  have hbase := au_matrix_rank A B hB t t0 ht ht0
  apply Nat.le_antisymm
  · apply au_append_mixed_rank_le A B m v hm hv p q hp hq hqn t t0 ht ht0 _
    · rw [hbase]
      exact au_append_rank_ge _ _
    · exact le_rfl
  · apply au_append_mixed_rank_le A B m v hm hv p q hp hq hqn t0 t ht0 ht _
    · rw [← hbase]
      exact au_append_rank_ge _ _
    · exact le_rfl

private theorem au_side_held_transport (A : HOL.TranslatedArmAffineDesign)
    {r c d d0 : ℕ} (B : Matrix (Fin r) (Fin c) (Polynomial ℚ))
    (m v : Fin c → Polynomial ℚ) (hB : au_minors B⊆au_minorPool A)
    (hm : au_minors (au_append B m)⊆au_minorPool A)
    (hv : au_minors (au_append B v)⊆au_minorPool A)
    (p q : Polynomial ℚ) (hp : p∈au_minorPool A) (hq : q∈au_minorPool A) (hqn : q≠0)
    (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A)
    (e : (Fin d → ℚ) ≃ₗ[ℚ] (B.map (Polynomial.evalRingHom t)).mulVecLin.ker)
    (e0 : (Fin d0 → ℚ) ≃ₗ[ℚ] (B.map (Polynomial.evalRingHom t0)).mulVecLin.ker)
    (early early0 : ℕ) :
    (⟨lownerJointKernelMomentsField (B.map (Polynomial.evalRingHom t))
      (fun j => ((m j).eval t,(v j).eval t)) e,early⟩ : LownerArmSide).held (p.eval t/q.eval t)=
    (⟨lownerJointKernelMomentsField (B.map (Polynomial.evalRingHom t0))
      (fun j => ((m j).eval t0,(v j).eval t0)) e0,early0⟩ : LownerArmSide).held (p.eval t0/q.eval t0) := by
  rw [au_side_held_rank,au_side_held_rank]
  change c-(au_append (B.map (Polynomial.evalRingHom t))
      (fun j => (v j).eval t-(p.eval t/q.eval t)*(m j).eval t)).rank=
    c-(au_append (B.map (Polynomial.evalRingHom t0))
      (fun j => (v j).eval t0-(p.eval t0/q.eval t0)*(m j).eval t0)).rank
  rw [au_append_mixed_rank_eq A B m v hB hm hv p q hp hq hqn t t0 ht ht0]

private theorem au_augment_as_append {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℚ)
    (load : Fin c → ℚ × ℚ) (z : ℚ) :
    au_augment B load z=au_append B (fun j => (load j).2-z*(load j).1) := rfl

private theorem au_side_level_transport (A : HOL.TranslatedArmAffineDesign)
    {r c d d0 : ℕ} (B : Matrix (Fin r) (Fin c) (Polynomial ℚ))
    (m v : Fin c → Polynomial ℚ) (hB : au_minors B⊆au_minorPool A)
    (hm : au_minors (au_append B m)⊆au_minorPool A)
    (hv : au_minors (au_append B v)⊆au_minorPool A)
    (p q : Polynomial ℚ) (hp : p∈au_minorPool A) (hq : q∈au_minorPool A) (hqn : q≠0)
    (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A)
    (e : (Fin d → ℚ) ≃ₗ[ℚ] (B.map (Polynomial.evalRingHom t)).mulVecLin.ker)
    (e0 : (Fin d0 → ℚ) ≃ₗ[ℚ] (B.map (Polynomial.evalRingHom t0)).mulVecLin.ker)
    (early early0 : ℕ) :
    (⟨lownerJointKernelMomentsField (B.map (Polynomial.evalRingHom t))
      (fun j => ((m j).eval t,(v j).eval t)) e,early⟩ : LownerArmSide).level=some (p.eval t/q.eval t) ↔
    (⟨lownerJointKernelMomentsField (B.map (Polynomial.evalRingHom t0))
      (fun j => ((m j).eval t0,(v j).eval t0)) e0,early0⟩ : LownerArmSide).level=some (p.eval t0/q.eval t0) := by
  have hbase := au_matrix_rank A B hB t t0 ht ht0
  have hmass := au_matrix_rank A (au_append B m) hm t t0 ht ht0
  rw [au_append_eval,au_append_eval] at hmass
  have hmix := au_append_mixed_rank_eq A B m v hB hm hv p q hp hq hqn t t0 ht ht0
  rw [au_side_level_rank,au_side_level_rank]
  simp only [au_augment_as_append,zero_mul,sub_zero]
  rw [hmass,hbase,hmix]

private theorem au_ratio_zero_iff (A : HOL.TranslatedArmAffineDesign)
    (p q : Polynomial ℚ) (hp : p∈au_minorPool A) (hq : q∈au_minorPool A) (hqn : q≠0)
    (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) :
    p.eval t/q.eval t=0 ↔ p.eval t0/q.eval t0=0 := by
  have hzero : (0 : Polynomial ℚ)∈au_minorPool A := by simp [au_minorPool]
  have hone : (1 : Polynomial ℚ)∈au_minorPool A := by simp [au_minorPool]
  simpa using au_ratios_eq_iff A p 0 q 1 hp hzero hq hone hqn one_ne_zero t t0 ht ht0

private theorem au_minors_submatrix {r c m n : ℕ}
    (B : Matrix (Fin r) (Fin c) (Polynomial ℚ))
    (rows : Fin m ↪ Fin r) (cols : Fin n ↪ Fin c)
    (hr : StrictMono rows) (hc : StrictMono cols) :
    au_minors (B.submatrix rows cols)⊆au_minors B := by
  classical
  intro p hp
  obtain ⟨d,hd,hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨⟨e,f⟩,hef,rfl⟩ := Finset.mem_image.mp hp
  have hs := (Finset.mem_filter.mp hef).2
  have hn : d≤min r c := le_min
    (by simpa using Fintype.card_le_of_injective (e.trans rows) (e.trans rows).injective)
    (by simpa using Fintype.card_le_of_injective (f.trans cols) (f.trans cols).injective)
  have heq : ((B.submatrix rows cols).submatrix e f).det=
      (B.submatrix (e.trans rows) (f.trans cols)).det := by
    rfl
  rw [heq]
  exact au_minor_mem B hn _ _ (hr.comp hs.1) (hc.comp hs.2)

private theorem au_minors_transpose {r c : ℕ}
    (B : Matrix (Fin r) (Fin c) (Polynomial ℚ)) : au_minors B.transpose⊆au_minors B := by
  classical
  intro p hp
  obtain ⟨d,hd,hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨⟨e,f⟩,hef,rfl⟩ := Finset.mem_image.mp hp
  have hs := (Finset.mem_filter.mp hef).2
  have hn : d≤min r c := le_min
    (by simpa using Fintype.card_le_of_injective f f.injective)
    (by simpa using Fintype.card_le_of_injective e e.injective)
  have heq : (B.transpose.submatrix e f).det=(B.submatrix f e).det := by
    rw [← Matrix.det_transpose]
    rfl
  rw [heq]
  exact au_minor_mem B hn f e hs.2 hs.1

private def au_core {r c : ℕ} (J : Matrix (Fin (r+2)) (Fin (c+2)) (Polynomial ℚ)) :
    Matrix (Fin r) (Fin c) (Polynomial ℚ) :=
  J.submatrix (Fin.castAdd 2) (Fin.castAdd 2)

private def au_bottomMass {r c : ℕ} (J : Matrix (Fin (r+2)) (Fin (c+2)) (Polynomial ℚ)) :
    Fin c → Polynomial ℚ := fun j => J ⟨r,by omega⟩ (j.castAdd 2)

private def au_bottomValue {r c : ℕ} (J : Matrix (Fin (r+2)) (Fin (c+2)) (Polynomial ℚ)) :
    Fin c → Polynomial ℚ := fun j => J ⟨r+1,by omega⟩ (j.castAdd 2)

private theorem au_mass_submatrix {r c : ℕ}
    (J : Matrix (Fin (r+2)) (Fin (c+2)) (Polynomial ℚ)) :
    au_append (au_core J) (au_bottomMass J)=J.submatrix Fin.castSucc (Fin.castAdd 2) := by
  apply Matrix.ext
  intro i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [au_append,au_bottomMass,Fin.snoc] <;> rfl
  · simp [au_append,au_core,Fin.snoc] <;> rfl

private theorem au_value_submatrix {r c : ℕ}
    (J : Matrix (Fin (r+2)) (Fin (c+2)) (Polynomial ℚ)) :
    au_append (au_core J) (au_bottomValue J)=
      J.submatrix (Fin.succAbove ⟨r,by omega⟩) (Fin.castAdd 2) := by
  apply Matrix.ext
  intro i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [au_append,au_bottomValue,Fin.snoc,Fin.succAbove,Fin.lt_def] <;> rfl
  · simp [au_append,au_core,Fin.snoc,Fin.succAbove,Fin.lt_def] <;> rfl

private theorem au_core_minors {r c : ℕ}
    (J : Matrix (Fin (r+2)) (Fin (c+2)) (Polynomial ℚ)) :
    au_minors (au_core J)⊆au_minors J := by
  apply au_minors_submatrix J (Fin.castAddEmb 2) (Fin.castAddEmb 2)
  · intro i j h; exact h
  · intro i j h; exact h

private theorem au_mass_minors {r c : ℕ}
    (J : Matrix (Fin (r+2)) (Fin (c+2)) (Polynomial ℚ)) :
    au_minors (au_append (au_core J) (au_bottomMass J))⊆au_minors J := by
  rw [au_mass_submatrix]
  apply au_minors_submatrix J Fin.castSuccEmb (Fin.castAddEmb 2)
  · intro i j h; exact h
  · intro i j h; exact h

private theorem au_value_minors {r c : ℕ}
    (J : Matrix (Fin (r+2)) (Fin (c+2)) (Polynomial ℚ)) :
    au_minors (au_append (au_core J) (au_bottomValue J))⊆au_minors J := by
  rw [au_value_submatrix]
  apply au_minors_submatrix J (Fin.succAboveEmb ⟨r,by omega⟩) (Fin.castAddEmb 2)
  · exact Fin.strictMono_succAbove _
  · intro i j h; exact h

private theorem au_bordered_pools (A : HOL.TranslatedArmAffineDesign) {r c : ℕ}
    (J : Matrix (Fin (r+2)) (Fin (c+2)) (Polynomial ℚ))
    (hJ : au_minors J⊆au_minorPool A) :
    (au_minors (au_core J)⊆au_minorPool A) ∧
    (au_minors (au_append (au_core J) (au_bottomMass J))⊆au_minorPool A) ∧
    (au_minors (au_append (au_core J) (au_bottomValue J))⊆au_minorPool A) ∧
    (au_minors (au_core J.transpose)⊆au_minorPool A) ∧
    (au_minors (au_append (au_core J.transpose) (au_bottomMass J.transpose))⊆au_minorPool A) ∧
    (au_minors (au_append (au_core J.transpose) (au_bottomValue J.transpose))⊆au_minorPool A) := by
  have ht := (au_minors_transpose J).trans hJ
  exact ⟨(au_core_minors J).trans hJ,(au_mass_minors J).trans hJ,(au_value_minors J).trans hJ,
    (au_core_minors J.transpose).trans ht,(au_mass_minors J.transpose).trans ht,
    (au_value_minors J.transpose).trans ht⟩

private theorem au_source_prefix (A : TranslatedArmAffineDesign) (M : TranslatedArmMode) (u : ℕ)
    (src : AffineTerm) (hm : src∈(lownerAffineClass A M u).terms)
    (j : ℕ) (hj : j≤(lownerAffineClass A M u).geometry.periods) (T : ℚ) :
    let a := lownerAffineClass A M u
    au_evalDigit T (((affinePrefix a.geometry.periods (affineDigitScale a)
      (affineWeightDenominator a.terms) src)[j]?).getD AffineDigit.zero)=
      armScaleDigit ((affineDigitScale a:ℚ)*(affineWeightDenominator a.terms:ℚ))
        ((((au_specialTerm T src).prefix a.geometry.periods)[j]?).getD LownerDigit.zero) := by
  dsimp only
  have hPhase := (affineTerm_phase_bounds A M u src hm).1
  have hWeight := affineWeight_den_dvd (lownerAffineClass A M u).terms src hm
  have hDigits (k : ℕ) (hk : k<(lownerAffineClass A M u).geometry.periods)
      (e : ℕ) (he : e=1 ∨ e=2) :
      (src.phase.den*k+src.phase.num.natAbs)^e∣affineDigitScale (lownerAffineClass A M u) := by
    unfold affineDigitScale
    exact (affineTerm_pole_digit_dvd A M u src hm k e hk he).trans (dvd_mul_right _ _)
  exact au_prefix_specialize_digit src _ _ _ j hj hPhase hWeight hDigits T

private theorem au_evalDigit_zero (T : ℚ) : au_evalDigit T AffineDigit.zero=LownerDigit.zero := by
  simp [au_evalDigit,readAffineDigit,AffineDigit.zero,LownerDigit.zero]

private theorem au_evalDigit_plus (T : ℚ) (a b : AffineDigit) :
    au_evalDigit T (a.plus b)=(au_evalDigit T a).add (au_evalDigit T b) := by
  change LownerDigit.mk _ _=LownerDigit.mk _ _
  congr 1
  all_goals
    simp only [au_evalDigit,readAffineDigit_plus,Int.cast_add,LownerDigit.add]
    ring

private theorem au_evalScaledFold {α : Type*} (T c : ℚ) (xs : List α)
    (f : α → AffineDigit) (g : α → LownerDigit)
    (z : AffineDigit) (z0 : LownerDigit)
    (hSource : ∀ a∈xs, au_evalDigit T (f a)=armScaleDigit c (g a))
    (hStart : au_evalDigit T z=armScaleDigit c z0) :
    au_evalDigit T (xs.foldl (fun acc a => acc.plus (f a)) z)=
      armScaleDigit c (xs.foldl (fun acc a => acc.add (g a)) z0) := by
  induction xs generalizing z z0 with
  | nil => exact hStart
  | cons a xs ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    · intro b hb
      exact hSource b (List.mem_cons_of_mem a hb)
    · rw [au_evalDigit_plus,hStart,hSource a (List.mem_cons_self)]
      exact armScaleDigit_add c z0 (g a)

private theorem au_windowDigit_specialize (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (u : ℕ) (i : LownerFormulaIndex) (w : LownerFormulaWindow) (j : ℕ) (T : ℚ) :
    let a := lownerAffineClass A M u
    au_evalDigit T (affineWindowDigitAt a i w j)=
      armScaleDigit ((affineDigitScale a:ℚ)*(affineWeightDenominator a.terms:ℚ))
        (lownerReadDigit (a.terms.map fun src =>
          (au_specialTerm T src,(au_specialTerm T src).prefix a.geometry.periods))
          (fun src => lownerArmDigitCount w src.label j a.geometry.periods (i.floors[src.label]?.getD 0))) := by
  dsimp only
  unfold affineWindowDigitAt lownerReadDigit
  rw [List.foldl_map]
  apply au_evalScaledFold
  · intro src hm
    unfold affineWindowTermDigit
    exact au_source_prefix A M u src hm _ (min_le_left _ _) T
  · rw [au_evalDigit_zero,armScaleDigit_zero]

private theorem au_windowDigit_actual (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (u : ℕ) (i : LownerFormulaIndex) (w : LownerFormulaWindow)
    (j : ℕ) (T : ℚ) (hT : A.PreservesSupport T) :
    let a := lownerAffineClass A M u
    let ar := lownerArmClass (A.specialize T) M u
    au_evalDigit T (affineWindowDigitAt a i w j)=
      armScaleDigit ((affineDigitScale a:ℚ)*(affineWeightDenominator a.terms:ℚ))
        (lownerReadDigit ar.prefixes
          (fun src => lownerArmDigitCount w src.label j ar.periods (i.floors[src.label]?.getD 0))) := by
  dsimp only
  rw [au_windowDigit_specialize]
  congr 1
  unfold LownerArmClass.prefixes
  rw [au_class_terms_specialize A hA T hT M u]
  simp only [List.map_map,Function.comp_def,affineCovers_periods A T hT M u]

private theorem au_window_scale_ne_zero (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (u : ℕ) :
    ((affineDigitScale (lownerAffineClass A M u):ℚ)*
      (affineWeightDenominator (lownerAffineClass A M u).terms:ℚ))≠0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (affineDigitScale_pos _)))
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (affineWeightDenominator_pos _)))

private def au_intEval (T : ℚ) : List ℤ → ℚ
  | [] => 0
  | c::cs => (c : ℚ)+T*au_intEval T cs

private def au_listSlopeCheck (coeffs : List (List ℤ)) (T : ℚ) : Bool :=
  coeffs.all fun cs => cs.all (· == 0) || au_intEval T cs != 0

private theorem au_intEval_correct (T : ℚ) (cs : List ℤ) :
    au_intEval T cs=((denote cs).map (Int.castRingHom ℚ)).eval T := by
  induction cs with
  | nil => simp [au_intEval,denote]
  | cons c cs ih => simp [au_intEval,denote,ih]

private theorem au_intCoeffs_zero (cs : List ℤ) (h : cs.all (· == 0)=true) : denote cs=0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [denote,h.1,ih h.2]
    simp

private theorem au_not_exceptional_of_listCheck (A : TranslatedArmAffineDesign) (T : ℚ)
    (cert : List (List ℤ))
    (hCover : ∀ p∈au_pool A, ∃ cs∈cert, ∃ δ : ℚ, δ≠0 ∧
      (denote cs).map (Int.castRingHom ℚ)=Polynomial.C δ*p)
    (hCheck : au_listSlopeCheck cert T=true) : T∉translatedAffineExceptionalSlopes A := by
  intro hT
  obtain ⟨p,hp,hr⟩ := Finset.mem_biUnion.mp hT
  by_cases hpz : p=0
  · simp [hpz] at hr
  rw [if_neg hpz] at hr
  have hroot : p.eval T=0 := (Polynomial.mem_roots hpz).mp (Multiset.mem_toFinset.mp hr)
  obtain ⟨cs,hcs,δ,hδ,heq⟩ := hCover p hp
  have hc : (cs.all (· == 0) || (au_intEval T cs != 0))=true := List.all_eq_true.mp hCheck cs hcs
  rcases Bool.or_eq_true_iff.mp hc with hz | hn
  · have hd := au_intCoeffs_zero cs hz
    have he : Polynomial.C δ*p=0 := by rw [← heq,hd]; simp
    exact hpz ((mul_eq_zero.mp he).resolve_left (by simpa using hδ))
  · have hev := congrArg (fun p : Polynomial ℚ => p.eval T) heq
    rw [← au_intEval_correct] at hev
    simp only [Polynomial.eval_mul,Polynomial.eval_C,hroot,mul_zero] at hev
    exact (bne_iff_ne.mp hn) hev

#print axioms au_preservesSupport
#print axioms au_representative_good
#print axioms au_template_value_of_counted
#print axioms au_rank_eq_of_minor_zeros
#print axioms au_border_det
#print axioms au_matrix_subrank
#print axioms au_side_level_rank
#print axioms au_side_held_rank
#print axioms au_ratios_eq_iff
#print axioms au_prefix_specialize_digit
#print axioms au_append_minor_linear
#print axioms au_fraction_relation_iff
#print axioms au_level_representation
#print axioms au_append_mixed_rank_eq
#print axioms au_side_held_transport
#print axioms au_side_level_transport
#print axioms au_ratio_zero_iff
#print axioms au_bordered_pools
#print axioms au_windowDigit_actual
#print axioms au_not_exceptional_of_listCheck
private theorem au_normalAffine_eval (a : ℤ × ℤ) (T : ℚ) :
    (au_poly (normalAffine a)).eval T=(a.1:ℚ)+(a.2:ℚ)*T := by
  simp [au_poly,normalAffine,Normal.poly_ofList,denote,mul_comm]

private theorem au_int_div_cast (a d : ℤ) (hd : d∣a) (hdn : d≠0) :
    ((a/d : ℤ) : ℚ)=(a:ℚ)/(d:ℚ) := by
  apply (eq_div_iff (Int.cast_ne_zero.mpr hdn)).mpr
  rw [← Int.cast_mul,Int.ediv_mul_cancel hd]

private theorem au_rawEntry_eval (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j k : ℕ) (T : ℚ)
    (hDiv : j≠k → ∀ linear : Bool,
      let v := subCoeffs (affineRawWindowDigit a i w k).value (affineRawWindowDigit a i w j).value
      (k:ℤ)-j ∣ if linear then v.2 else v.1) :
    (au_poly (affineRawWindowEntry a i w j k)).eval T=
      lownerBlockEntry (fun r => au_evalDigit T (affineRawWindowDigit a i w r)) j k := by
  unfold affineRawWindowEntry lownerBlockEntry
  by_cases hjk : j=k
  · subst k
    simp only [ite_true,au_normalAffine_eval]
    rfl
  · simp only [hjk,ite_false]
    rw [au_normalAffine_eval]
    have hg : (k:ℤ)-(j:ℤ)≠0 := by omega
    have h0 := hDiv hjk false
    have h1 := hDiv hjk true
    dsimp only at h0 h1 ⊢
    simp only [Bool.false_eq_true,ite_false,ite_true] at h0 h1
    rw [au_int_div_cast _ _ h0 hg,au_int_div_cast _ _ h1 hg]
    simp only [au_evalDigit,readAffineDigit,subCoeffs,Int.cast_sub,Int.cast_natCast,Bool.false_eq_true,ite_false,ite_true]
    ring

private theorem au_actual_raw_gap (A : TranslatedArmAffineDesign) (M : TranslatedArmMode) (u : ℕ)
    (i : LownerFormulaIndex) (w : LownerFormulaWindow) (j k : ℕ) (hNe : j≠k)
    (hJ : j<(armCountedWindowBounds i w).upper) (hK : k<(armCountedWindowBounds i w).upper)
    (hUpper : (armCountedWindowBounds i w).upper≤
      ⌈(lownerAffineClass A M u).geometry.upper/(lownerAffineClass A M u).geometry.lowerEnd⌉₊)
    (linear : Bool) :
    let a := lownerAffineClass A M u
    let v := subCoeffs (affineRawWindowDigit a i w k).value (affineRawWindowDigit a i w j).value
    (k:ℤ)-j ∣ if linear then v.2 else v.1 := by
  apply affineRawWindow_gap _ i w j k hNe hJ hK hUpper
  intro t ht l hl
  simpa only [pow_one] using affineTerm_pole_digit_dvd A M u t ht l 1 hl (Or.inl rfl)

#print axioms au_rawEntry_eval
#print axioms au_actual_raw_gap

private theorem au_dedup_image_congr {α β γ δ : Type*} [DecidableEq β] [DecidableEq γ]
    (xs : List α) (f : α → β) (g : α → γ) (F : β → δ) (G : γ → δ)
    (hEq : ∀ a∈xs, ∀ b∈xs, f a=f b ↔ g a=g b)
    (hVal : ∀ a∈xs, F (f a)=G (g a)) :
    ((xs.map f).eraseDups).map F=((xs.map g).eraseDups).map G := by
  cases hxs : xs with
  | nil => rfl
  | cons a xs =>
    rw [hxs] at hEq hVal
    simp only [List.map_cons,List.eraseDups_cons,List.map_cons]
    apply congrArg₂ List.cons
    · exact hVal a List.mem_cons_self
    · have hfilter : xs.filter (fun b => !(f b==f a))=xs.filter (fun b => !(g b==g a)) := by
        apply List.filter_congr
        intro b hb
        have he := hEq b (List.mem_cons_of_mem a hb) a List.mem_cons_self
        by_cases hfb : f b=f a
        · simp [hfb,he.mp hfb]
        · have hgb : g b≠g a := mt he.mpr hfb
          simp [hfb,hgb]
      simp only [List.filter_map,Function.comp_def]
      rw [← hfilter]
      apply au_dedup_image_congr
      · intro b hb c hc
        exact hEq b (List.mem_cons_of_mem a (List.mem_filter.mp hb).1)
          c (List.mem_cons_of_mem a (List.mem_filter.mp hc).1)
      · intro b hb
        exact hVal b (List.mem_cons_of_mem a (List.mem_filter.mp hb).1)
termination_by xs.length
decreasing_by
  simp_wf
  have hl := List.length_filter_le (fun x => !(f x==f a)) xs
  have hn := congrArg List.length hxs
  simp only [List.length_cons] at hn
  omega

#print axioms au_dedup_image_congr

end CatalanCore.Uniform.Content.Generic.UR
