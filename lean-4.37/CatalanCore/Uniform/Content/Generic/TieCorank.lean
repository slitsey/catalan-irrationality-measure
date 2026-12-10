module

public import CatalanCore.Uniform.Content.Generic.TheoremU
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# Theorem U(c): the corank of the tie matrix

Over a field `k`, with `𝔗_c = [[0, Q̄_A], [P̄_A, P̄_T Q̄_T]]` (`tie`):

`corank 𝔗_c = dim ker Q̄_{≤c} + dim Rel`,

where `ker Q̄_{≤c} = ker Q̄_A ∩ ker Q̄_T` (`kerQle`), `Y = Q̄_T (ker Q̄_A)` (`tieY`) and
`Rel = {(α, y) : y ∈ Y, P̄_A α + P̄_T y = 0}` (`relSpace`).  The statement with the roles of
`P` and `Q` exchanged is this theorem applied to the transposed factorisation.
-/

namespace CatalanCore.Uniform.Content.Generic

open Matrix

/-- `Sum.elim f g = 0` iff both parts vanish. -/
lemma elim_eq_zero_iff {α β k : Type*} [Zero k] (f : α → k) (g : β → k) :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨rfl, rfl⟩
    funext x
    cases x <;> rfl

/-- Rank-nullity for a submodule and a linear map: `dim K = dim g(K) + dim (K ∩ ker g)`. -/
lemma finrank_eq_map_add_inf_ker {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] (g : V →ₗ[k] W) (K : Submodule k V) :
    Module.finrank k K
      = Module.finrank k (K.map g) + Module.finrank k ↥(K ⊓ LinearMap.ker g) := by
  have h := LinearMap.finrank_range_add_finrank_ker (g.domRestrict K)
  rw [LinearMap.range_domRestrict] at h
  have hker : LinearMap.ker (g.domRestrict K) = (LinearMap.ker g).comap K.subtype := by
    ext x
    simp [LinearMap.mem_ker]
  rw [hker] at h
  have h2 : Module.finrank k ((LinearMap.ker g).comap K.subtype)
      = Module.finrank k ↥(K ⊓ LinearMap.ker g) := by
    rw [← Submodule.finrank_map_subtype_eq K ((LinearMap.ker g).comap K.subtype),
      Submodule.map_comap_subtype]
  omega

section TieCorank

variable {k : Type*} [Field k] {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
  [DecidableEq ι]

/-- `ker Q̄_{≤c}`: the vectors killed by the rows `A ∪ T` of `Q̄`. -/
def kerQle (a : ι → ℤ) (c : ℤ) (Q : Matrix ι n k) : Submodule k (n → k) :=
  LinearMap.ker (rowA Q a c).mulVecLin ⊓ LinearMap.ker (rowT Q a c).mulVecLin

/-- `Y = Q̄_T (ker Q̄_A)`: the tie coordinates realised by a vector killed by `Q̄_A`. -/
def tieY (a : ι → ℤ) (c : ℤ) (Q : Matrix ι n k) : Submodule k (Tied a c → k) :=
  Submodule.map (rowT Q a c).mulVecLin (LinearMap.ker (rowA Q a c).mulVecLin)

/-- `(α, y) ↦ P̄_A α + P̄_T y`. -/
noncomputable def relMap (a : ι → ℤ) (c : ℤ) (P : Matrix n ι k) :
    ((Below a c → k) × (Tied a c → k)) →ₗ[k] (n → k) :=
  (colA P a c).mulVecLin.comp (LinearMap.fst k _ _)
    + (colT P a c).mulVecLin.comp (LinearMap.snd k _ _)

/-- `Rel = {(α, y) ∈ k^A ⊕ Y : P̄_A α + P̄_T y = 0}`. -/
noncomputable def relSpace (a : ι → ℤ) (c : ℤ) (P : Matrix n ι k) (Q : Matrix ι n k) :
    Submodule k ((Below a c → k) × (Tied a c → k)) :=
  Submodule.prod ⊤ (tieY a c Q) ⊓ LinearMap.ker (relMap a c P)

omit [DecidableEq n] [Fintype ι] [DecidableEq ι] in
lemma mem_kerQle (a : ι → ℤ) (c : ℤ) (Q : Matrix ι n k) (x : n → k) :
    x ∈ kerQle a c Q ↔ (rowA Q a c).mulVec x = 0 ∧ (rowT Q a c).mulVec x = 0 := by
  simp [kerQle, LinearMap.mem_ker]

omit [DecidableEq n] [Fintype ι] [DecidableEq ι] in
lemma mem_tieY (a : ι → ℤ) (c : ℤ) (Q : Matrix ι n k) (y : Tied a c → k) :
    y ∈ tieY a c Q ↔ ∃ x, (rowA Q a c).mulVec x = 0 ∧ (rowT Q a c).mulVec x = y := by
  simp [tieY, Submodule.mem_map, LinearMap.mem_ker]

omit [DecidableEq n] [DecidableEq ι] in
lemma mem_relSpace (a : ι → ℤ) (c : ℤ) (P : Matrix n ι k) (Q : Matrix ι n k)
    (α : Below a c → k) (y : Tied a c → k) :
    (α, y) ∈ relSpace a c P Q ↔ y ∈ tieY a c Q ∧
      (colA P a c).mulVec α + (colT P a c).mulVec y = 0 := by
  simp [relSpace, relMap, Submodule.mem_prod, LinearMap.mem_ker]

/-- The kernel of the tie matrix. -/
lemma mem_ker_tie (a : ι → ℤ) (c : ℤ) (P : Matrix n ι k) (Q : Matrix ι n k)
    (z : Below a c ⊕ n → k) :
    z ∈ LinearMap.ker (tie a c P Q).mulVecLin ↔
      (rowA Q a c).mulVec (z ∘ Sum.inr) = 0 ∧
      (colA P a c).mulVec (z ∘ Sum.inl) + (colT P a c * rowT Q a c).mulVec (z ∘ Sum.inr) = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, tie, Matrix.fromBlocks_mulVec,
    elim_eq_zero_iff, Matrix.zero_mulVec, zero_add]

/-- **Theorem U(c).**  `corank 𝔗_c = dim ker Q̄_{≤c} + dim Rel`. -/
theorem corank_tie (a : ι → ℤ) (c : ℤ) (P : Matrix n ι k) (Q : Matrix ι n k) :
    corank (tie a c P Q)
      = Module.finrank k (kerQle a c Q) + Module.finrank k (relSpace a c P Q) := by
  have h1 : corank (tie a c P Q)
      = Module.finrank k (LinearMap.ker (tie a c P Q).mulVecLin) := by
    have h := LinearMap.finrank_range_add_finrank_ker (tie a c P Q).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h
    have hr : (tie a c P Q).rank
        = Module.finrank k (LinearMap.range (tie a c P Q).mulVecLin) :=
      (Matrix.finrank_range_mulVecLin _).symm
    unfold corank
    omega
  let g : (Below a c ⊕ n → k) →ₗ[k] (Below a c → k) × (Tied a c → k) :=
    LinearMap.prod (LinearMap.funLeft k k Sum.inl)
      ((rowT Q a c).mulVecLin.comp (LinearMap.funLeft k k Sum.inr))
  let e : (n → k) →ₗ[k] (Below a c ⊕ n → k) :=
    { toFun := fun x => Sum.elim 0 x
      map_add' := fun x y => by funext i; cases i <;> simp
      map_smul' := fun r x => by funext i; cases i <;> simp }
  have hg : ∀ z : Below a c ⊕ n → k, g z = (z ∘ Sum.inl, (rowT Q a c).mulVec (z ∘ Sum.inr)) := fun z => rfl
  have he : ∀ x : n → k, e x = Sum.elim (0 : Below a c → k) x := fun x => rfl
  have he_inl : ∀ x : n → k, e x ∘ Sum.inl = 0 := fun x => by rw [he]; exact Sum.elim_comp_inl _ _
  have he_inr : ∀ x : n → k, e x ∘ Sum.inr = x := fun x => by rw [he]; exact Sum.elim_comp_inr _ _
  have he_inj : Function.Injective e := by
    intro x y hxy
    funext i
    have := congrFun hxy (Sum.inr i)
    simpa [he] using this
  have hmap : (LinearMap.ker (tie a c P Q).mulVecLin).map g = relSpace a c P Q := by
    ext ⟨α, y⟩
    rw [Submodule.mem_map, mem_relSpace]
    constructor
    · rintro ⟨z, hz, hgz⟩
      obtain ⟨h1', h2'⟩ := (mem_ker_tie a c P Q z).1 hz
      rw [hg] at hgz
      have hα : z ∘ Sum.inl = α := congrArg Prod.fst hgz
      have hy : (rowT Q a c).mulVec (z ∘ Sum.inr) = y := congrArg Prod.snd hgz
      refine ⟨(mem_tieY a c Q y).2 ⟨z ∘ Sum.inr, h1', hy⟩, ?_⟩
      rw [← hα, ← hy, Matrix.mulVec_mulVec]
      exact h2'
    · rintro ⟨hy, hrel⟩
      obtain ⟨x, hx, hxy⟩ := (mem_tieY a c Q y).1 hy
      refine ⟨Sum.elim α x, (mem_ker_tie a c P Q _).2 ?_, ?_⟩
      · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
        refine ⟨hx, ?_⟩
        rw [← Matrix.mulVec_mulVec, hxy]
        exact hrel
      · rw [hg]
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
        rw [hxy]
  have hinf : LinearMap.ker (tie a c P Q).mulVecLin ⊓ LinearMap.ker g
      = (kerQle a c Q).map e := by
    ext z
    rw [Submodule.mem_inf, Submodule.mem_map]
    constructor
    · rintro ⟨hz, hgz⟩
      obtain ⟨h1', h2'⟩ := (mem_ker_tie a c P Q z).1 hz
      rw [LinearMap.mem_ker, hg] at hgz
      have hα : z ∘ Sum.inl = 0 := congrArg Prod.fst hgz
      have hy : (rowT Q a c).mulVec (z ∘ Sum.inr) = 0 := congrArg Prod.snd hgz
      refine ⟨z ∘ Sum.inr, (mem_kerQle a c Q _).2 ⟨h1', hy⟩, ?_⟩
      funext i
      rw [he]
      cases i with
      | inl i => exact (congrFun hα i).symm
      | inr i => rfl
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx1, hx2⟩ := (mem_kerQle a c Q x).1 hx
      refine ⟨(mem_ker_tie a c P Q _).2 ?_, ?_⟩
      · rw [he_inl, he_inr, Matrix.mulVec_zero, zero_add, ← Matrix.mulVec_mulVec, hx2,
          Matrix.mulVec_zero]
        exact ⟨hx1, rfl⟩
      · rw [LinearMap.mem_ker, hg, he_inl, he_inr, hx2]
        try rfl
  have hC := finrank_eq_map_add_inf_ker g (LinearMap.ker (tie a c P Q).mulVecLin)
  have hD : Module.finrank k ((kerQle a c Q).map e) = Module.finrank k (kerQle a c Q) :=
    (Submodule.equivMapOfInjective e he_inj _).finrank_eq.symm
  rw [hmap, hinf, hD] at hC
  omega

end TieCorank

end CatalanCore.Uniform.Content.Generic

