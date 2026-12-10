module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryRealAnalytic

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem real_roots_ncard_eq_indices {P : Parameters} (d : AlgebraicData P) (x : ℝ)
    (r : Fin 4 → ℂ) (hi : Function.Injective r)
    (hr : ∀ w : ℂ, d.G w x = 0 ↔ ∃ i, r i = w) :
    Set.ncard {w : ℝ | d.G w x = 0} = Set.ncard {i : Fin 4 | (r i).im = 0} := by
  let A : Set (Fin 4) := {i | (r i).im = 0}
  have he : {w : ℝ | d.G w x = 0} = (fun i => (r i).re) '' A := by
    ext w
    constructor
    · intro hw
      obtain ⟨i,he⟩ := (hr w).mp hw
      refine ⟨i,?_,?_⟩
      · simp only [A,he,Complex.ofReal_im,mem_setOf_eq]
      · simp only [he,Complex.ofReal_re]
    · rintro ⟨i,hi,rfl⟩
      have him : (r i).im = 0 := hi
      have hri : r i = ((r i).re : ℂ) := by apply Complex.ext <;> simp [him]
      exact (hr _).mpr ⟨i,hri⟩
  have hinj : Set.InjOn (fun i => (r i).re) A := by
    intro i hiA j hjA he
    apply hi
    apply Complex.ext he
    exact hiA.trans hjA.symm
  rw [he]
  exact hinj.ncard_image

theorem boundary_real_indices_count {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (hxca : x ≠ d.ca) :
    Set.ncard {i : Fin 4 | (boundaryValue (y i) x).im = 0} =
      (![4,2,4,2,0,2,4,2,4] : Fin 9 → ℕ) I := by
  obtain ⟨_,_,_,_,_,_,h1,hm⟩ := interval_away_ends e I hx
  have hi := boundaryValue_injective h hy I hx hx0 hxca
  have hr := quartic_roots_exhaust d x (fun i => boundaryValue (y i) x)
    (h.degree x (by exact_mod_cast hx0) (by exact_mod_cast h1) (by exact_mod_cast hm)) hi
    (fun i => boundaryValue_quartic h I hx hx0 (y i) (hy.analytic i) (hy.quartic i))
  exact (real_roots_ncard_eq_indices d x _ hi hr).symm.trans (h.real_root_counts I x hx hx0 hxca)

theorem boundary_all_real_of_count_four {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (hxca : x ≠ d.ca)
    (hfour : (![4,2,4,2,0,2,4,2,4] : Fin 9 → ℕ) I = 4) :
    ∀ i, star (boundaryValue (y i) x) = boundaryValue (y i) x := by
  have hc := boundary_real_indices_count h hy I hx hx0 hxca
  rw [hfour] at hc
  have hA : {i : Fin 4 | (boundaryValue (y i) x).im = 0} = Set.univ :=
    (Set.eq_univ_iff_ncard _).mpr (by simpa using hc)
  intro i
  have him : (boundaryValue (y i) x).im = 0 := by
    change i ∈ {i : Fin 4 | (boundaryValue (y i) x).im = 0}
    rw [hA]
    trivial
  apply Complex.ext <;> simp [him]

#print axioms boundary_real_indices_count
#print axioms boundary_all_real_of_count_four

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets


