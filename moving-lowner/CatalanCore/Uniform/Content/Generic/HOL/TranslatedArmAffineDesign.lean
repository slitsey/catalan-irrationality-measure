module

public import CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmDesign

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.HOL

/-- The two rational coefficients of every pole weight are its constant and
linear coefficient, in that order. The translated geometry is independent of
the parameter. -/
structure TranslatedArmAffineDesign where
  terms : List (ℚ × ℕ × (ℚ × ℚ))
  modes : List TranslatedArmMode
  stride : ℕ := 1
  depth : ℕ := 0

namespace TranslatedArmAffineDesign

/-- Specialization keeps the original term order, including repetitions. -/
def specialize (A : TranslatedArmAffineDesign) (T : ℚ) : TranslatedArmDesign :=
  ⟨A.terms.map fun t => (t.1, t.2.1, t.2.2.1 + t.2.2.2 * T),
    A.modes, A.stride, A.depth⟩

def netWeight (A : TranslatedArmAffineDesign) (s : ℚ) (m : ℕ) : ℚ × ℚ :=
  let ts := A.terms.filter fun t => t.1 = s ∧ t.2.1 = m
  ((ts.map fun t => t.2.2.1).sum, (ts.map fun t => t.2.2.2).sum)

def collectedTerms (A : TranslatedArmAffineDesign) : List (ℚ × ℕ × (ℚ × ℚ)) :=
  let keys := (A.terms.map fun t => (t.1, t.2.1)).eraseDups
  (keys.map fun k => (k.1, k.2, A.netWeight k.1 k.2)).filter fun t => t.2.2 != (0, 0)

def shifts (A : TranslatedArmAffineDesign) : List ℚ :=
  (A.collectedTerms.map Prod.fst).eraseDups

def SimpleCovers (A : TranslatedArmAffineDesign) : Prop :=
  0 < A.stride ∧ A.collectedTerms ≠ [] ∧ A.modes ≠ [] ∧
    (∀ t ∈ A.collectedTerms, 0 < t.1 ∧ t.1 ≤ 1 ∧ t.2.1 = 1) ∧
    ((A.collectedTerms.map fun t => t.2.2.1).sum = 0) ∧
    ((A.collectedTerms.map fun t => t.2.2.2).sum = 0) ∧
    ∀ M ∈ A.modes, M.Covers A.shifts

instance (A : TranslatedArmAffineDesign) : Decidable A.SimpleCovers := by
  unfold SimpleCovers
  infer_instance

/-- No nonzero collected affine weight becomes zero at this parameter. -/
def PreservesSupport (A : TranslatedArmAffineDesign) (T : ℚ) : Prop :=
  ∀ t ∈ A.collectedTerms, t.2.2.1 + t.2.2.2 * T ≠ 0

instance (A : TranslatedArmAffineDesign) (T : ℚ) : Decidable (A.PreservesSupport T) := by
  unfold PreservesSupport
  infer_instance

private theorem sum_specialize (ts : List (ℚ × ℕ × (ℚ × ℚ))) (T : ℚ) :
    (ts.map fun t => t.2.2.1 + t.2.2.2 * T).sum =
      (ts.map fun t => t.2.2.1).sum + (ts.map fun t => t.2.2.2).sum * T := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem specialize_netCoeff (A : TranslatedArmAffineDesign) (T s : ℚ) (m : ℕ) :
    (A.specialize T).toCauchy.netCoeff s m =
      (A.netWeight s m).1 + (A.netWeight s m).2 * T := by
  simp only [specialize, TranslatedArmDesign.toCauchy, CauchyScheme.netCoeff,
    netWeight, List.filter_map, List.map_map]
  exact sum_specialize _ T

/-- Collecting at a support-preserving parameter commutes with collecting the
two coefficients first. The order of keys is preserved as well. -/
theorem collectedTerms_specialize (A : TranslatedArmAffineDesign) (T : ℚ)
    (hT : A.PreservesSupport T) :
    (A.specialize T).collectedTerms =
      A.collectedTerms.map fun t => (t.1, t.2.1, t.2.2.1 + t.2.2.2 * T) := by
  let keys := (A.terms.map fun t => (t.1, t.2.1)).eraseDups
  let a (k : ℚ × ℕ) := (k.1, k.2, A.netWeight k.1 k.2)
  let f (t : ℚ × ℕ × (ℚ × ℚ)) := (t.1, t.2.1, t.2.2.1 + t.2.2.2 * T)
  have hkeys : ((A.specialize T).terms.map fun t => (t.1, t.2.1)).eraseDups = keys := by
    simp only [specialize, keys, List.map_map]
    rfl
  unfold TranslatedArmDesign.collectedTerms
  rw [hkeys]
  simp_rw [specialize_netCoeff]
  change ((keys.map (f ∘ a)).filter fun t => t.2.2 != 0) =
    ((keys.map a).filter fun t => t.2.2 != (0, 0)).map f
  rw [← List.map_map, List.filter_map]
  apply congrArg (List.map f)
  apply List.filter_congr
  intro t ht
  have hs : (t.2.2.1 + t.2.2.2 * T ≠ 0) ↔ t.2.2 ≠ (0, 0) := by
    constructor
    · intro h hz
      exact h (by rw [hz]; simp)
    · intro h
      exact hT t (List.mem_filter.mpr ⟨ht, bne_iff_ne.mpr h⟩)
  apply Bool.eq_iff_iff.mpr
  change (t.2.2.1 + t.2.2.2 * T != 0) = true ↔ (t.2.2 != (0, 0)) = true
  simpa only [bne_iff_ne] using hs

theorem specialize_shifts (A : TranslatedArmAffineDesign) (T : ℚ)
    (hT : A.PreservesSupport T) : (A.specialize T).shifts = A.shifts := by
  simp only [TranslatedArmDesign.shifts, shifts, collectedTerms_specialize A T hT,
    List.map_map]
  rfl

theorem specialize_covers (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (T : ℚ) (hT : A.PreservesSupport T) : (A.specialize T).Covers := by
  unfold TranslatedArmDesign.Covers
  rw [specialize_shifts A T hT, collectedTerms_specialize A T hT]
  refine ⟨hA.1, ?_, hA.2.2.1, ?_, ?_, hA.2.2.2.2.2.2⟩
  · simpa using hA.2.1
  · rintro _ ht
    obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
    obtain ⟨h0, h1, ho⟩ := hA.2.2.2.1 t hm
    exact ⟨h0, h1, by simp [ho], by simp [ho]⟩
  · have hfilter : ((A.collectedTerms.map fun t =>
        (t.1, t.2.1, t.2.2.1 + t.2.2.2 * T)).filter fun t => t.2.1 == 1) =
          A.collectedTerms.map (fun t => (t.1, t.2.1, t.2.2.1 + t.2.2.2 * T)) :=
      List.filter_eq_self.mpr (fun _ ht => by
        obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
        simp [hA.2.2.2.1 t hm |>.2.2])
    rw [hfilter]
    rw [List.map_map]
    change (A.collectedTerms.map fun t => t.2.2.1 + t.2.2.2 * T).sum = 0
    rw [sum_specialize, hA.2.2.2.2.1, hA.2.2.2.2.2.1, zero_mul, add_zero]

#print axioms collectedTerms_specialize
#print axioms specialize_covers

end TranslatedArmAffineDesign

end CatalanCore.Uniform.Content.Generic.HOL
