module
public import Mathlib
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Set Polynomial

theorem enumeration_eq_of_one_point {T ι : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] [Finite ι] (a : ι → T → ℂ) (y : T → ℂ)
    (ha : ∀ k, Continuous (a k)) (hy : Continuous y)
    (hi : ∀ t, Function.Injective (fun k => a k t))
    (hcover : ∀ t, ∃ k, y t=a k t) (k0 : ι) (t0 : T) (h0 : y t0=a k0 t0) :
    ∀ t, y t=a k0 t := by
  classical
  let E : ι → Set T := fun k => {t | y t=a k t}
  have hc (k : ι) : IsClosed (E k) := isClosed_eq hy (ha k)
  have heq : E k0=(⋃ j : {j : ι // j≠k0}, E j.val)ᶜ := by
    ext t
    simp only [Set.mem_compl_iff,Set.mem_iUnion,E,Set.mem_setOf_eq]
    constructor
    · intro he ⟨j,hj⟩
      exact j.property (hi t (hj.symm.trans he))
    · intro hn
      obtain ⟨j,hj⟩ := hcover t
      by_cases h : j=k0
      · simpa only [h] using hj
      · exact False.elim (hn ⟨⟨j,h⟩,hj⟩)
  have ho : IsOpen (E k0) := by
    rw [heq]
    exact (isClosed_iUnion_of_finite (fun j : {j : ι // j≠k0} => hc j.val)).isOpen_compl
  have hall : E k0=univ := (show IsClopen (E k0) from ⟨hc k0,ho⟩).eq_univ ⟨t0,h0⟩
  intro t
  have ht : t∈E k0 := by rw [hall]; exact mem_univ t
  exact ht

theorem four_roots_cover (p : ℂ[X]) (hd : p.natDegree=4) (a : Fin 4 → ℂ)
    (hi : Function.Injective a) (hr : ∀ k, p.eval (a k)=0)
    (z : ℂ) (hz : p.eval z=0) : ∃ k, z=a k := by
  classical
  let A : Finset ℂ := Finset.univ.image a
  have hA : A.card=4 := by
    rw [Finset.card_image_of_injective _ hi]
    simp
  by_contra hn
  have hzA : z∉A := by
    intro hh
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hh
    exact hn ⟨k,hk.symm⟩
  have hzero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p (insert z A)
    (by
      intro w hw
      rcases Finset.mem_insert.mp hw with he | he
      · simpa only [he] using hz
      · obtain ⟨k,_,hk⟩ := Finset.mem_image.mp he
        simpa only [hk] using hr k)
    (by rw [Finset.card_insert_of_notMem hzA,hA,hd]; norm_num)
  rw [hzero] at hd
  norm_num at hd
#print axioms enumeration_eq_of_one_point
#print axioms four_roots_cover
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
