module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedValuation
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Copied

open CatalanCore.Uniform.Content.Generic.HOL Matrix

section Labels

variable {α : Type*} [DecidableEq α]

private def indexedGet [Inhabited α] (xs : List α) {n : ℕ} (i : Fin n) : α :=
  xs.getD i.val default

private def Enumerates {ι : Type*} (f : ι → α) (xs : List α) : Prop :=
  Function.Injective f ∧ ∀ x, x ∈ Set.range f ↔ x ∈ xs

private theorem indexedGet_enum [Inhabited α] {xs : List α} {n : ℕ}
    (hl : xs.length = n) (hn : xs.Nodup) :
    Enumerates (indexedGet xs : Fin n → α) xs := by
  subst n
  have hg (i : Fin xs.length) : indexedGet xs i = xs.get i := by
    simp [indexedGet, List.getD_eq_getElem, i.isLt]
  constructor
  · intro i j hij
    exact hn.injective_get (by simpa only [hg] using hij)
  · intro x
    simp only [Set.mem_range, hg, List.mem_iff_get]

private theorem enum_sum {ι κ : Type*} {xs ys : List α} {f : ι → α} {g : κ → α}
    (hf : Enumerates f xs) (hg : Enumerates g ys) (hd : xs.Disjoint ys) :
    Enumerates (Sum.elim f g) (xs ++ ys) := by
  constructor
  · intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (hf.1 h)
      | inr j =>
        exact (hd ((hf.2 _).mp ⟨i, rfl⟩) ((hg.2 _).mp ⟨j, h.symm⟩)).elim
    | inr i =>
      cases b with
      | inl j =>
        exact (hd ((hf.2 _).mp ⟨j, rfl⟩) ((hg.2 _).mp ⟨i, h⟩)).elim
      | inr j => exact congrArg Sum.inr (hg.1 h)
  · intro x
    rw [List.mem_append, ← hf.2 x, ← hg.2 x]
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩

private noncomputable def enumEquiv {ι κ : Type*} {xs ys : List α}
    {f : ι → α} {g : κ → α} (hf : Enumerates f xs) (hg : Enumerates g ys)
    (hm : ∀ x, x ∈ xs ↔ x ∈ ys) : ι ≃ κ :=
  (Equiv.ofInjective f hf.1).trans
    ((Set.equivOfEq (Set.ext fun x => (hf.2 x).trans ((hm x).trans (hg.2 x).symm))).trans
      (Equiv.ofInjective g hg.1).symm)

private theorem enumEquiv_apply {ι κ : Type*} {xs ys : List α}
    {f : ι → α} {g : κ → α} (hf : Enumerates f xs) (hg : Enumerates g ys)
    (hm : ∀ x, x ∈ xs ↔ x ∈ ys) (i : ι) :
    g (enumEquiv hf hg hm i) = f i := by
  unfold enumEquiv
  simp only [Equiv.trans_apply, Equiv.apply_ofInjective_symm, Set.equivOfEq_apply]
  rfl

end Labels

section Bordered

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

private theorem det_reindex_val {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix κ κ K) (e f : ι ≃ κ) :
    v (M.submatrix e f).det = v M.det := by
  have hf : f = e.trans (e.symm.trans f) := by ext; simp
  rw [hf]
  change v ((M.submatrix id (e.symm.trans f)).submatrix e e).det = _
  rw [det_submatrix_equiv_self, det_permute', AddValuation.map_mul]
  have hs : v ((((Equiv.Perm.sign (e.symm.trans f)) : ℤˣ) : ℤ) : K) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (e.symm.trans f)) with h | h <;> simp [h]
  rw [hs, zero_add]

private theorem labeled_det_val {ι κ α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [DecidableEq α] (A : α → α → K)
    {r c : ι → α} {r' c' : κ → α} {rs cs rs' cs' : List α}
    (hr : Enumerates r rs) (hc : Enumerates c cs)
    (hr' : Enumerates r' rs') (hc' : Enumerates c' cs')
    (hrm : ∀ x, x ∈ rs ↔ x ∈ rs') (hcm : ∀ x, x ∈ cs ↔ x ∈ cs') :
    v (Matrix.of (fun i j => A (r i) (c j))).det =
      v (Matrix.of (fun i j => A (r' i) (c' j))).det := by
  let e := enumEquiv hr hr' hrm
  let f := enumEquiv hc hc' hcm
  have hm : (Matrix.of (fun i j => A (r' i) (c' j))).submatrix e f =
      Matrix.of (fun i j => A (r i) (c j)) := by
    ext i j
    simp only [submatrix_apply, of_apply, e, f, enumEquiv_apply]
  rw [← hm]
  exact det_reindex_val _ _ _

private def tagged (xs : List ℕ) (b : Bool) : List (ℕ × Bool) :=
  xs.map fun n => (n, b)

private abbrev getTag (xs : List ℕ) (b : Bool) {n : ℕ} (i : Fin n) : ℕ × Bool :=
  (indexedGet xs i, b)

private theorem tag_enum {n : ℕ} (xs : List ℕ) (b : Bool) (hl : xs.length = n) (hn : xs.Nodup) :
    Enumerates (getTag xs b : Fin n → ℕ × Bool) (tagged xs b) := by
  have he := indexedGet_enum hl hn
  constructor
  · intro i j h
    exact he.1 (congrArg Prod.fst h)
  · intro item
    constructor
    · rintro ⟨i, rfl⟩
      exact List.mem_map.mpr ⟨_, (he.2 _).mp ⟨i, rfl⟩, rfl⟩
    · intro h
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      obtain ⟨i, hi⟩ := (he.2 w).mpr hw
      exact ⟨i, by simp only [getTag, hi]⟩

private def borderEntry (A : ℕ → ℕ → K) (i j : ℕ × Bool) : K :=
  match i.2, j.2 with
  | false, false => A i.1 j.1
  | true, false | false, true => if i.1 = j.1 then 1 else 0
  | true, true => 0

private theorem schur_explicit_blocks (A : ℕ → ℕ → K) (pr pc : List ℕ)
    (rr rc : List (ℕ × Bool)) :
    let r : Fin rr.length → ℕ × Bool := indexedGet rr
    let c : Fin rr.length → ℕ × Bool := indexedGet rc
    let B : Matrix (Fin pr.length) (Fin rr.length) K :=
      Matrix.of fun i j => borderEntry A (getTag pr false i) (c j)
    let C : Matrix (Fin rr.length) (Fin pr.length) K :=
      Matrix.of fun i j => borderEntry A (r i) (getTag pc false j)
    let D : Matrix (Fin rr.length) (Fin rr.length) K := Matrix.of fun i j => borderEntry A (r i) (c j)
    translatedLownerSchur A pr pc rr rc = D - C * (translatedLownerPivotBlock A pr pc)⁻¹ * B := by
  classical
  dsimp only
  let r : Fin rr.length → ℕ × Bool := indexedGet rr
  let c : Fin rr.length → ℕ × Bool := indexedGet rc
  let B' : Matrix (Fin pr.length) (Fin rr.length) K :=
    Matrix.of fun i j =>
      if (c j).2 then (if indexedGet pr i = (c j).1 then 1 else 0) else A (indexedGet pr i) (c j).1
  let C' : Matrix (Fin rr.length) (Fin pr.length) K :=
    Matrix.of fun i j =>
      if (r i).2 then (if (r i).1 = indexedGet pc j then 1 else 0) else A (r i).1 (indexedGet pc j)
  let D' : Matrix (Fin rr.length) (Fin rr.length) K :=
    Matrix.of fun i j => match (r i).2, (c j).2 with
      | false, false => A (r i).1 (c j).1
      | true, false | false, true => if (r i).1 = (c j).1 then 1 else 0
      | true, true => 0
  change D' - C' * (translatedLownerPivotBlock A pr pc)⁻¹ * B' = _
  have hB : B' = Matrix.of (fun (i : Fin pr.length) (j : Fin rr.length) =>
      borderEntry A (getTag pr false i) (c j)) := by
    ext i j
    cases h : (c j).2 <;> simp [B', borderEntry, h]
  have hC : C' = Matrix.of (fun (i : Fin rr.length) (j : Fin pr.length) =>
      borderEntry A (r i) (getTag pc false j)) := by
    ext i j
    cases h : (r i).2 <;> simp [C', borderEntry, h]
  have hD : D' = Matrix.of (fun i j => borderEntry A (r i) (c j)) := by
    ext i j
    cases hi : (r i).2 <;> cases hj : (c j).2 <;> simp [D', borderEntry, hi, hj]
  rw [hB, hC, hD]

private theorem mem_tagged {xs : List ℕ} {b : Bool} {i : ℕ × Bool} :
    i ∈ tagged xs b ↔ i.1 ∈ xs ∧ i.2 = b := by
  rcases i with ⟨w, role⟩
  simp [tagged, eq_comm]

private theorem tagged_nodup (xs : List ℕ) (b : Bool) (h : xs.Nodup) :
    (tagged xs b).Nodup :=
  h.map (fun _ _ he => congrArg Prod.fst he)

private theorem tagged_disjoint {xs ys : List ℕ} {b c : Bool}
    (h : b ≠ c ∨ xs.Disjoint ys) : (tagged xs b).Disjoint (tagged ys c) := by
  intro x hx hy
  obtain ⟨hx, hb⟩ := mem_tagged.mp hx
  obtain ⟨hy, hc⟩ := mem_tagged.mp hy
  exact h.elim (fun hn => hn (hb.symm.trans hc)) (fun hd => hd hx hy)

private def omitLabels (xs ys : List ℕ) : List ℕ := xs.filter (fun w => w ∉ ys)

private theorem mem_omit {xs ys : List ℕ} {w : ℕ} :
    w ∈ omitLabels xs ys ↔ w ∈ xs ∧ w ∉ ys := by
  simp [omitLabels]

private theorem omit_disjoint (xs ys : List ℕ) : ys.Disjoint (omitLabels xs ys) :=
  fun _ hy hx => (mem_omit.mp hx).2 hy

private theorem border_partition (xs ys ps qs : List ℕ) (item : ℕ × Bool) :
    item ∈ tagged ps false ++ translatedLownerResidual xs ps qs ys ↔
      item ∈ tagged xs false ++ (tagged (omitLabels ps xs) false ++ tagged (omitLabels qs ys) true) := by
  change item ∈ tagged ps false ++
    (tagged (omitLabels xs ps) false ++ tagged (omitLabels qs ys) true) ↔ _
  rcases item with ⟨n, flag⟩
  cases flag <;>
    simp only [List.mem_append, mem_tagged,
      mem_omit, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, or_false, false_or] <;>
    tauto

private theorem residual_nodup (xs ys ps qs : List ℕ) (hx : xs.Nodup) (hq : qs.Nodup) :
    (translatedLownerResidual xs ps qs ys).Nodup := by
  change (tagged (omitLabels xs ps) false ++ tagged (omitLabels qs ys) true).Nodup
  refine List.nodup_append.mpr ⟨tagged_nodup _ _ (hx.filter _), tagged_nodup _ _ (hq.filter _), ?_⟩
  intro a ha b hb he
  exact tagged_disjoint (Or.inl (by decide : false ≠ true)) ha (he ▸ hb)

private theorem pivot_residual_disjoint (xs ys ps qs : List ℕ) :
    (tagged ps false).Disjoint (translatedLownerResidual xs ps qs ys) := by
  intro a ha hb
  change a ∈ tagged (omitLabels xs ps) false ++ tagged (omitLabels qs ys) true at hb
  rcases List.mem_append.mp hb with hb | hb
  · exact (tagged_disjoint (Or.inr (omit_disjoint xs ps)) ha hb)
  · exact (tagged_disjoint (Or.inl (by decide : false ≠ true)) ha hb)

private theorem schur_det_val (A : ℕ → ℕ → K) (pr pc : List ℕ)
    (rr rc : List (ℕ × Bool)) (hu : v (translatedLownerPivotBlock A pr pc).det = 0) :
    let r : Fin pr.length ⊕ Fin rr.length → ℕ × Bool :=
      Sum.elim (getTag pr false) (indexedGet rr)
    let c : Fin pr.length ⊕ Fin rr.length → ℕ × Bool :=
      Sum.elim (getTag pc false) (indexedGet rc)
    v (Matrix.of (fun i j => borderEntry A (r i) (c j))).det =
      v (translatedLownerSchur A pr pc rr rc).det := by
  classical
  dsimp only
  let pivot := translatedLownerPivotBlock A pr pc
  let r : Fin rr.length → ℕ × Bool := indexedGet rr
  let c : Fin rr.length → ℕ × Bool := indexedGet rc
  let B : Matrix (Fin pr.length) (Fin rr.length) K :=
    Matrix.of fun i j => borderEntry A (getTag pr false i) (c j)
  let C : Matrix (Fin rr.length) (Fin pr.length) K :=
    Matrix.of fun i j => borderEntry A (r i) (getTag pc false j)
  let D := Matrix.of fun i j => borderEntry A (r i) (c j)
  have pull : (Matrix.of fun i j => borderEntry A
      (Sum.elim (getTag pr false) r i) (Sum.elim (getTag pc false) c j)) =
      Matrix.fromBlocks pivot B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  have hp : IsUnit pivot.det := isUnit_iff_ne_zero.mpr fun h => by
    have hh := hu
    rw [← show pivot.det = _ from rfl, h, AddValuation.map_zero] at hh
    exact WithTop.top_ne_coe hh
  letI := Matrix.invertibleOfIsUnitDet pivot hp
  rw [pull, Matrix.det_fromBlocks₁₁, AddValuation.map_mul, show v pivot.det = 0 from hu, zero_add]
  rw [Matrix.invOf_eq_nonsing_inv]
  rw [schur_explicit_blocks]

private theorem physical_det_val (A : ℕ → ℕ → K) (xs ys pr pc : List ℕ)
    (hy : ys.length = xs.length) (hxN : xs.Nodup) (hyN : ys.Nodup)
    (hpr : pr.Nodup) (hpc : pc.Nodup) :
    let mr := omitLabels pr xs
    let mc := omitLabels pc ys
    let r : Fin xs.length ⊕ (Fin mr.length ⊕ Fin mc.length) → ℕ × Bool :=
      Sum.elim (getTag xs false) (Sum.elim (getTag mr false) (getTag mc true))
    let c : Fin xs.length ⊕ (Fin mr.length ⊕ Fin mc.length) → ℕ × Bool :=
      Sum.elim (getTag ys false) (Sum.elim (getTag mr true) (getTag mc false))
    v (Matrix.of (fun i j => borderEntry A (r i) (c j))).det =
      v (translatedLownerPivotBlock A xs ys).det := by
  classical
  dsimp only
  let mr := omitLabels pr xs
  let mc := omitLabels pc ys
  let residualRow : Fin mr.length ⊕ Fin mc.length → ℕ × Bool :=
    Sum.elim (getTag mr false) (getTag mc true)
  let κ : Fin mr.length ⊕ Fin mc.length → ℕ × Bool :=
    Sum.elim (getTag mr true) (getTag mc false)
  let upper := Matrix.of (fun (i : Fin xs.length) (j : Fin mr.length ⊕ Fin mc.length) =>
    borderEntry A (getTag xs false i) (κ j))
  let lower := Matrix.of (fun (i : Fin mr.length ⊕ Fin mc.length) (j : Fin xs.length) =>
    borderEntry A (residualRow i) (getTag ys false j))
  let mixed := Matrix.of (fun (i : Fin mr.length) (j : Fin mc.length) =>
    A (indexedGet mr i) (indexedGet mc j))
  let residual := Matrix.of (fun i j => borderEntry A (residualRow i) (κ j))
  have hmr := indexedGet_enum (n := mr.length) rfl (hpr.filter (fun w => w ∉ xs))
  have hmc := indexedGet_enum (n := mc.length) rfl (hpc.filter (fun w => w ∉ ys))
  have hys := indexedGet_enum hy hyN
  have hz : ∀ (i : Fin mc.length) (j : Fin xs.length), indexedGet mc i ≠ indexedGet ys j := by
    intro i j he
    exact omit_disjoint pc ys ((hys.2 _).mp ⟨j, rfl⟩) ((hmc.2 _).mp ⟨i, he⟩)
  have hreorder : (Matrix.of fun i j => borderEntry A
      (Sum.elim (getTag xs false) residualRow i) (Sum.elim (getTag ys false) κ j)) =
    Matrix.fromBlocks (translatedLownerPivotBlock A xs ys) upper lower residual := by
    ext i j
    cases i <;> cases j <;> rfl
  let upperRight := Matrix.of (fun (i : Fin xs.length) (j : Fin mc.length) =>
    A (indexedGet xs i) (indexedGet mc j))
  let lowerLeft := Matrix.of (fun (i : Fin mr.length) (j : Fin xs.length) =>
    A (indexedGet mr i) (indexedGet ys j))
  have hxs := indexedGet_enum (n := xs.length) rfl hxN
  have hrZero : ∀ (i : Fin xs.length) (j : Fin mr.length), indexedGet xs i ≠ indexedGet mr j := by
    intro i j he
    exact omit_disjoint pr xs ((hxs.2 _).mp ⟨i, rfl⟩) ((hmr.2 _).mp ⟨j, he.symm⟩)
  have hTail : (Matrix.fromBlocks (translatedLownerPivotBlock A xs ys) upper lower residual).det =
      (translatedLownerPivotBlock A xs ys).det := by
    let rs := Equiv.sumAssoc (Fin xs.length) (Fin mr.length) (Fin mc.length)
    have hBlock : (Matrix.fromBlocks (translatedLownerPivotBlock A xs ys) upper lower residual).submatrix rs rs =
        Matrix.fromBlocks
          (Matrix.fromBlocks (translatedLownerPivotBlock A xs ys) 0 lowerLeft 1)
          (Matrix.fromRows upperRight mixed) 0 1 := by
      rw [← hreorder]
      ext (i | i) (j | j)
      · cases i with
        | inl i =>
          cases j with
          | inl j => rfl
          | inr j =>
            change (if indexedGet xs i = indexedGet mr j then (1 : K) else 0) = 0
            simp only [if_neg (hrZero i j)]
        | inr i =>
          cases j with
          | inl j => rfl
          | inr j =>
            change (if indexedGet mr i = indexedGet mr j then 1 else 0) = _
            rw [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
            exact if_congr ⟨fun h => hmr.1 h, congrArg _⟩ rfl rfl
      · cases i <;> rfl
      · cases j with
        | inl j =>
          change (if indexedGet mc i = indexedGet ys j then (1 : K) else 0) = 0
          simp only [if_neg (hz i j)]
        | inr j => rfl
      · change (if indexedGet mc i = indexedGet mc j then 1 else 0) = _
        rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        exact if_congr ⟨fun h => hmc.1 h, congrArg _⟩ rfl rfl
    rw [← det_submatrix_equiv_self rs, hBlock, det_fromBlocks_zero₂₁, det_one, mul_one,
      det_fromBlocks_zero₁₂, det_one, mul_one]
  rw [hreorder, hTail]

/-- Adding the omitted-pivot unit rows and columns realizes the determinant of
the selected physical minor up to sign. A unit corner leaves exactly the
bordered residual valuation. Both the permutation and corner may depend on
the selected minor. -/
theorem translatedLownerBordered_det_val (A : ℕ → ℕ → K) (xs ys pr pc : List ℕ)
    (hx : xs.Nodup) (hy : ys.Nodup) (hp : pr.Nodup) (hq : pc.Nodup)
    (hl : ys.length = xs.length) (hpivot : pc.length = pr.length)
    (hs : (translatedLownerResidual ys pc pr xs).length =
      (translatedLownerResidual xs pr pc ys).length)
    (hu : v (translatedLownerPivotBlock A pr pc).det = 0) :
    v (translatedLownerPivotBlock A xs ys).det =
      v (translatedLownerSchur A pr pc (translatedLownerResidual xs pr pc ys)
        (translatedLownerResidual ys pc pr xs)).det := by
  classical
  let rr := translatedLownerResidual xs pr pc ys
  let rc := translatedLownerResidual ys pc pr xs
  let mr := omitLabels pr xs
  let mc := omitLabels pc ys
  have hr := enum_sum (tag_enum pr false rfl hp) (indexedGet_enum (n := rr.length) rfl
    (residual_nodup xs ys pr pc hx hq)) (pivot_residual_disjoint xs ys pr pc)
  have hc := enum_sum (tag_enum pc false hpivot hq) (indexedGet_enum (n := rr.length) hs
    (residual_nodup ys xs pc pr hy hp)) (pivot_residual_disjoint ys xs pc pr)
  have hmR := tag_enum mr false rfl (hp.filter (fun w => w ∉ xs))
  have hmC := tag_enum mc true rfl (hq.filter (fun w => w ∉ ys))
  have hR := enum_sum (tag_enum xs false rfl hx)
    (enum_sum hmR hmC (tagged_disjoint (Or.inl (by decide))))
    (by
      intro z hz hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact tagged_disjoint (Or.inr (omit_disjoint pr xs)) hz hmem
      · exact tagged_disjoint (Or.inl (by decide : false ≠ true)) hz hmem)
  have hC := enum_sum (tag_enum ys false hl hy)
    (enum_sum (tag_enum mr true rfl (hp.filter (fun w => w ∉ xs)))
      (tag_enum mc false rfl (hq.filter (fun w => w ∉ ys)))
      (tagged_disjoint (Or.inl (by decide))))
    (by
      intro z hz hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact tagged_disjoint (Or.inl (by decide : false ≠ true)) hz hmem
      · exact tagged_disjoint (Or.inr (omit_disjoint pc ys)) hz hmem)
  have hPerm := labeled_det_val (v := v) (borderEntry A) hr hc hR hC
    (border_partition xs ys pr pc) (fun w =>
      (border_partition ys xs pc pr w).trans (by simp only [List.mem_append, mr, mc]; tauto))
  exact (physical_det_val A xs ys pr pc hl hx hy hp hq).symm.trans
    (hPerm.symm.trans (schur_det_val A pr pc rr rc hu))

private theorem getD_mem {β : Type*} [Inhabited β] {xs : List β} {n : ℕ}
    (hl : xs.length = n) (i : Fin n) : indexedGet xs i ∈ xs := by
  subst n
  rw [indexedGet, List.getD_eq_getElem xs default i.isLt]
  exact List.getElem_mem i.isLt

section Integral

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra R K] [IsFractionRing R K]

private theorem matrix_mul_integral {ι κ : Type*} {τ : Type*} [Fintype τ]
    {A : Matrix ι τ K} {B : Matrix τ κ K}
    (hA : ∀ i j, 0 ≤ v (A i j)) (hB : ∀ i j, 0 ≤ v (B i j)) :
    ∀ i j, 0 ≤ v ((A * B) i j) := by
  intro i j
  rw [Matrix.mul_apply]
  apply AddValuation.map_le_sum v
  intro k _
  rw [AddValuation.map_mul]
  exact add_nonneg (hA i k) (hB k j)

private theorem matrix_inv_integral
    (hvR : ∀ b : R, 0 ≤ v (algebraMap R K b))
    (hR : ∀ z : K, 0 ≤ v z → ∃ b : R, algebraMap R K b = z)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hA : ∀ i j, 0 ≤ v (A i j))
    (hu : v A.det = 0) : ∀ i j, 0 ≤ v (A⁻¹ i j) := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr fun h => by
    rw [h, AddValuation.map_zero] at hu
    exact WithTop.top_ne_coe hu
  let B := lownerIntegralMatrix hR A hA
  have hMap : (algebraMap R K).mapMatrix B = A := lownerIntegralMatrix_map hR A hA
  have hAdj : A.adjugate = B.adjugate.map (algebraMap R K) := by
    change A.adjugate = (algebraMap R K).mapMatrix B.adjugate
    rw [RingHom.map_adjugate, hMap]
  intro i j
  have hInv := Matrix.nonsing_inv_apply A hunit
  rw [show A⁻¹ i j = ((↑hunit.unit⁻¹ : K) • A.adjugate) i j from congrArg (fun M => M i j) hInv,
    Matrix.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val,
    IsUnit.unit_spec, AddValuation.map_mul, AddValuation.map_inv, hu, neg_zero, zero_add, hAdj]
  exact hvR (B.adjugate i j)

theorem translatedLownerSchur_integral
    (hvR : ∀ b : R, 0 ≤ v (algebraMap R K b))
    (hR : ∀ z : K, 0 ≤ v z → ∃ b : R, algebraMap R K b = z)
    (A : ℕ → ℕ → K) (pr pc : List ℕ) (rr rc : List (ℕ × Bool))
    (hpc : pc.length = pr.length) (hrc : rc.length = rr.length)
    (ha : ∀ w ∈ pr ++ (rr.filter fun a => !a.2).map Prod.fst,
      ∀ z ∈ pc ++ (rc.filter fun a => !a.2).map Prod.fst, 0 ≤ v (A w z))
    (hu : v (translatedLownerPivotBlock A pr pc).det = 0) :
    ∀ i j, 0 ≤ v (translatedLownerSchur A pr pc rr rc i j) := by
  classical
  let r : Fin rr.length → ℕ × Bool := indexedGet rr
  let c : Fin rr.length → ℕ × Bool := indexedGet rc
  let B : Matrix (Fin pr.length) (Fin rr.length) K :=
    Matrix.of fun i j => borderEntry A (getTag pr false i) (c j)
  let C : Matrix (Fin rr.length) (Fin pr.length) K :=
    Matrix.of fun i j => borderEntry A (r i) (getTag pc false j)
  let D : Matrix (Fin rr.length) (Fin rr.length) K :=
    Matrix.of fun i j => borderEntry A (r i) (c j)
  have hBorder (x y : ℕ × Bool) (hx : x.2 = false →
        x.1 ∈ pr ++ (rr.filter fun a => !a.2).map Prod.fst)
      (hy : y.2 = false →
        y.1 ∈ pc ++ (rc.filter fun a => !a.2).map Prod.fst) : 0 ≤ v (borderEntry A x y) := by
    rcases x with ⟨w,b⟩
    rcases y with ⟨z,d⟩
    cases b <;> cases d
    · exact ha w (hx rfl) z (hy rfl)
    · simp [borderEntry, apply_ite]
    · simp [borderEntry, apply_ite]
    · simp [borderEntry]
  have hPr (i : Fin pr.length) :
      indexedGet pr i ∈ pr ++ (rr.filter fun a => !a.2).map Prod.fst :=
    List.mem_append_left _ (getD_mem rfl i)
  have hPc (j : Fin pr.length) :
      indexedGet pc j ∈ pc ++ (rc.filter fun a => !a.2).map Prod.fst :=
    List.mem_append_left _ (getD_mem hpc j)
  have hRr (i : Fin rr.length) (hi : (r i).2 = false) :
      (r i).1 ∈ pr ++ (rr.filter fun a => !a.2).map Prod.fst :=
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨getD_mem rfl i, by simp [hi]⟩))
  have hRc (i : Fin rr.length) (hi : (c i).2 = false) :
      (c i).1 ∈ pc ++ (rc.filter fun a => !a.2).map Prod.fst :=
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨getD_mem hrc i, by simp [hi]⟩))
  have hB : ∀ i j, 0 ≤ v (B i j) := fun i j => hBorder _ _ (fun _ => hPr i) (hRc j)
  have hC : ∀ i j, 0 ≤ v (C i j) := fun i j => hBorder _ _ (hRr i) (fun _ => hPc j)
  have hD : ∀ i j, 0 ≤ v (D i j) := fun i j => hBorder _ _ (hRr i) (hRc j)
  have hP : ∀ i j, 0 ≤ v (translatedLownerPivotBlock A pr pc i j) :=
    fun i j => ha _ (hPr i) _ (hPc j)
  have hM := matrix_mul_integral (matrix_mul_integral hC
    (matrix_inv_integral hvR hR _ hP hu)) hB
  have hEq : translatedLownerSchur A pr pc rr rc =
      D - C * (translatedLownerPivotBlock A pr pc)⁻¹ * B := by
    exact schur_explicit_blocks A pr pc rr rc
  rw [hEq]
  exact fun i j => v.map_le_sub (hD i j) (hM i j)

end Integral

end Bordered

end CatalanCore.Uniform.Content.Generic.UR
