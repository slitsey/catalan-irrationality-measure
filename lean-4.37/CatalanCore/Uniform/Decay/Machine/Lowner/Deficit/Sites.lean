module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Contour
public import CatalanCore.Uniform.Decay.Machine.Lowner.EP
public import CatalanCore.Uniform.Decay.Machine.Gas.Curve

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory
open CatalanCore.Uniform.Decay.Class

private theorem list_max_bound {L : List ℝ} {r : ℝ} (hr : r ∈ L) : r ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hr
  | cons a L ih =>
    rcases List.mem_cons.mp hr with h | h
    · subst r
      exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private def radius (cs : Coset) (pt : ℕ → ℝ) : ℝ :=
  (cs.support.map fun iv => max |iv.1.val pt| |iv.2.val pt|).foldr max 0

private theorem coset_bound (cs : Coset) (pt : ℕ → ℝ) (n : ℕ) {q : ℚ}
    (hq : q ∈ cs.sites pt n) : |(q : ℝ)| ≤ radius cs pt := by
  classical
  unfold Coset.sites at hq
  split at hq
  · simp at hq
  · obtain ⟨iv,hiv,hlo,hhi⟩ := (Finset.mem_filter.mp hq).2
    have hb : max |iv.1.val pt| |iv.2.val pt| ≤ radius cs pt :=
      list_max_bound (List.mem_map.mpr ⟨iv,hiv,rfl⟩)
    have hq' : |(q : ℝ)| ≤ max |iv.1.val pt| |iv.2.val pt| := by
      rw [abs_le]
      constructor
      · linarith [neg_le_abs (iv.1.val pt),le_max_left |iv.1.val pt| |iv.2.val pt|]
      · exact hhi.trans ((le_abs_self _).trans (le_max_right _ _))
    exact hq'.trans hb

/-- The lattice supports are uniformly bounded at every scale; no curve equations are needed. -/
theorem regular_sites (D : ClassDRationalDesign) (C : Curve (ep D)) :
    ∃ R : ℝ, ∀ (n : ℕ) k s, s ∈ (ep D).sites C.pt n k → ∀ p, ‖(ep D).image p k s‖ ≤ R := by
  classical
  let L := helperCosets D ++ probeCosets D
  let R := (L.map fun cs => radius cs C.pt).foldr max 0
  refine ⟨R,?_⟩
  intro n k s hs p
  unfold EP.sites at hs
  obtain ⟨c,_,hs⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hs
  have hb := coset_bound (((ep D).species k).cosets.get c) C.pt n hq
  have hmem : ((ep D).species k).cosets.get c ∈ L := List.get_mem _ _
  have hR : radius (((ep D).species k).cosets.get c) C.pt ≤ R :=
    list_max_bound (List.mem_map.mpr ⟨_,hmem,rfl⟩)
  have he : (ep D).image p k ((((q : ℝ) : ℂ),c.val,0)) = ((q : ℝ) : ℂ) := rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact hb.trans hR

/-- Every charge is +1, so the opposite-charge implication is vacuous. -/
theorem regular_apart (D : ClassDRationalDesign) (C : Curve (ep D)) :
    ∃ d0 : ℝ, 0 < d0 ∧ ∀ (n : ℕ) p k l (x y : Site),
      (ep D).chargeR p k * (ep D).chargeR p l < 0 →
      x ∈ (C.Γ k).support ∪ ((ep D).sites C.pt n k : Set Site) →
      y ∈ (C.Γ l).support ∪ ((ep D).sites C.pt n l : Set Site) →
        d0 ≤ ‖(ep D).image p k x - (ep D).image p l y‖ := by
  refine ⟨1,zero_lt_one,?_⟩
  intro n p k l x y hneg hx hy
  have hcharge (j : Fin (ep D).nSp) : (ep D).charges p j = 1 := rfl
  simp only [EP.chargeR,hcharge,Rat.cast_one,mul_one] at hneg
  exact (not_lt_of_ge zero_le_one hneg).elim

#print axioms regular_sites
#print axioms regular_apart
end CatalanCore.Uniform.Decay.Machine.Lowner

