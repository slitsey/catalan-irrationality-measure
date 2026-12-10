module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.RankCount
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Set Complex CatalanMeasure.Parametric

theorem enumeration_real_of_four_real_roots {P : Parameters} (d : AlgebraicData P) (x : ℝ)
    (r : Fin 4 → ℂ) (hinj : Function.Injective r)
    (hroot : ∀ w : ℂ, d.G w x = 0 ↔ ∃ i, r i = w)
    (hcard : Set.ncard {w : ℝ | d.G w x = 0} = 4) : ∀ i, (r i).im = 0 := by
  let A : Set ℝ := {w | d.G w x = 0}
  have hsub : Complex.ofReal '' A ⊆ Set.range r := by
    rintro w ⟨a,ha,rfl⟩
    obtain ⟨i,hi⟩ := (hroot a).mp ha
    exact ⟨i,hi⟩
  have hcA : (Complex.ofReal '' A).ncard = 4 := by
    rw [Set.ncard_image_of_injective A Complex.ofReal_injective]
    exact hcard
  have hcR : (Set.range r).ncard = 4 := by
    rw [Set.ncard_range_of_injective hinj]
    simp
  have he := Set.eq_of_subset_of_ncard_le hsub (by rw [hcA,hcR]) (Set.finite_range r)
  intro i
  have hi : r i ∈ Complex.ofReal '' A := he ▸ Set.mem_range_self i
  obtain ⟨a,ha,heq⟩ := hi
  rw [← heq]
  simp

theorem real_root_count_eq_real_index_count {P : Parameters} (d : AlgebraicData P) (x : ℝ)
    (r : Fin 4 → ℂ) (hi : Function.Injective r)
    (hr : ∀ w : ℂ, d.G w x=0 ↔ ∃ i, r i=w) :
    Set.ncard {w : ℝ | d.G w x=0}=Set.ncard {i : Fin 4 | (r i).im=0} := by
  let A : Set (Fin 4) := {i | (r i).im=0}
  have he : {w : ℝ | d.G w x=0}=(fun i => (r i).re) '' A := by
    ext w
    constructor
    · intro hw
      obtain ⟨i,he⟩ := (hr w).mp hw
      exact ⟨i,by simp only [A,he,Complex.ofReal_im,Set.mem_setOf_eq],by simp only [he,Complex.ofReal_re]⟩
    · rintro ⟨i,hi,rfl⟩
      have hri : r i=((r i).re : ℂ) := Complex.ext (by simp) hi
      exact (hr _).mpr ⟨i,hri⟩
  have hinj : Set.InjOn (fun i => (r i).re) A := by
    intro i hiA j hjA he
    apply hi
    exact Complex.ext he (hiA.trans hjA.symm)
  simpa only [he,A] using hinj.ncard_image

theorem conjugation_of_one_nonreal_pair (r : Fin 4 → ℂ) (hinj : Function.Injective r)
    (hconj : ∀ i, ∃ j, star (r i) = r j) (a b : Fin 4) (hab : a ≠ b)
    (ha : (r a).im ≠ 0) (hreal : ∀ i, i ≠ a → i ≠ b → (r i).im = 0) :
    ∀ i, star (r i) = r (Equiv.swap a b i) := by
  have habconj : star (r a) = r b := by
    obtain ⟨j,hj⟩ := hconj a
    have hja : j ≠ a := by
      intro he
      subst j
      have hh := congrArg Complex.im hj
      simp only [Complex.star_def,Complex.conj_im] at hh
      apply ha
      linarith
    have hjb : j = b := by
      by_contra hn
      have hjreal := hreal j hja hn
      have hh := congrArg Complex.im hj
      simp only [Complex.star_def,Complex.conj_im,hjreal] at hh
      exact ha (by linarith)
    simpa only [hjb] using hj
  have hba : star (r b) = r a := by
    have hh := congrArg star habconj
    simpa only [star_star] using hh.symm
  intro i
  by_cases hia : i = a
  · subst i
    simpa only [Equiv.swap_apply_left] using habconj
  by_cases hib : i = b
  · subst i
    simpa only [Equiv.swap_apply_right] using hba
  rw [Equiv.swap_apply_of_ne_of_ne hia hib]
  apply Complex.ext <;> simp [hreal i hia hib]
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
