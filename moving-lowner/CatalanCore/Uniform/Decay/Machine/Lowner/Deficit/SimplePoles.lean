module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Presentation
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open scoped BigOperators
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Class

private def Rep (Q : Polynomial ℚ) (f : RatFun) : Prop :=
  ∃ p : Polynomial ℚ, f = algebraMap (Polynomial ℚ) RatFun p / algebraMap (Polynomial ℚ) RatFun Q
private theorem rep_add {Q : Polynomial ℚ} {f g : RatFun} (hf : Rep Q f) (hg : Rep Q g) : Rep Q (f+g) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,by rw [hp,hq,map_add,add_div]⟩
private theorem rep_sub {Q : Polynomial ℚ} {f g : RatFun} (hf : Rep Q f) (hg : Rep Q g) : Rep Q (f-g) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,by rw [hp,hq,map_sub,sub_div]⟩
private theorem rep_sum {ι : Type*} {Q : Polynomial ℚ} (s : Finset ι) (f : ι → RatFun)
    (hf : ∀ i ∈ s, Rep Q (f i)) : Rep Q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact rep_add (hf a (Finset.mem_insert_self _ _)) (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem rep_simple {Q : Polynomial ℚ} (hQ : Q ≠ 0) (a c : ℚ)
    (ha : Polynomial.X-Polynomial.C a ∣ Q) :
    Rep Q (algebraMap ℚ RatFun c * (RatFunc.X-algebraMap ℚ RatFun a)⁻¹) := by
  have hc (r : ℚ) : RatFunc.C r = algebraMap ℚ RatFun r := congrArg (fun f : ℚ →+* RatFun => f r) (Subsingleton.elim _ _)
  obtain ⟨T,hT⟩ := ha
  have hT0 : T ≠ 0 := by intro h; apply hQ; rw [hT,h,mul_zero]
  have hQT : algebraMap (Polynomial ℚ) RatFun Q =
      (RatFunc.X-algebraMap ℚ RatFun a) * algebraMap (Polynomial ℚ) RatFun T := by
    simpa only [map_mul,map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C,hc]
      using congrArg (algebraMap (Polynomial ℚ) RatFun) hT
  refine ⟨Polynomial.C c * T,?_⟩
  rw [map_mul,RatFunc.algebraMap_C,hQT,mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hT0)]
  simp only [hc,div_eq_mul_inv]

private def ends (B : BlockCollection) : Finset ℚ :=
  Finset.univ.biUnion fun j : Fin B.n => {(B.block j).u,(B.block j).v}
private theorem mem_ends (B : BlockCollection) (j : Fin B.n) : (B.block j).u ∈ ends B ∧ (B.block j).v ∈ ends B := by
  classical
  exact ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,by simp⟩,
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,by simp⟩⟩

/-- All atom-field poles are simple, even when block endpoints coincide: the denominator
divides the product over the distinct endpoints, which is separable. -/
theorem atom_poles_simple (D : ClassDRationalDesign) :
    ∀ a ∈ (atomField D).Vpp.poles, (atomField D).Vpp.mult a ≤ 1 := by
  classical
  let s := (ends D.blocks.common ∪ ends D.blocks.row) ∪ ends D.blocks.column
  let Q : Polynomial ℚ := ∏ a ∈ s, (Polynomial.X-Polynomial.C a)
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun a ha => Polynomial.X_sub_C_ne_zero a)
  have hQsep : Q.Separable := Polynomial.separable_prod_X_sub_C_iff'.2 (fun x hx y hy hxy => hxy)
  have hB (B : BlockCollection) (w : ℚ) (hends : ∀ j : Fin B.n, (B.block j).u ∈ s ∧ (B.block j).v ∈ s) :
      Rep Q (blockSecond B w) := by
    unfold blockSecond
    apply rep_sum
    intro j hj
    rw [mul_sub]
    exact rep_sub
      (rep_simple hQ _ _ (Finset.dvd_prod_of_mem (fun a : ℚ => Polynomial.X-Polynomial.C a) (hends j).1))
      (rep_simple hQ _ _ (Finset.dvd_prod_of_mem (fun a : ℚ => Polynomial.X-Polynomial.C a) (hends j).2))
  have hcommon := hB D.blocks.common (-1) (fun j =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (mem_ends _ j).1),
     Finset.mem_union_left _ (Finset.mem_union_left _ (mem_ends _ j).2)⟩)
  have hrow := hB D.blocks.row (-1/2) (fun j =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (mem_ends _ j).1),
     Finset.mem_union_left _ (Finset.mem_union_right _ (mem_ends _ j).2)⟩)
  have hcolumn := hB D.blocks.column (-1/2) (fun j =>
    ⟨Finset.mem_union_right _ (mem_ends _ j).1,Finset.mem_union_right _ (mem_ends _ j).2⟩)
  let F := blockSecond D.blocks.common (-1) + blockSecond D.blocks.row (-1/2) + blockSecond D.blocks.column (-1/2)
  have hrep : Rep Q F := rep_add (rep_add hcommon hrow) hcolumn
  have hdiv : RatFunc.denom F ∣ Q := (RatFunc.denom_dvd hQ).2 hrep
  have hsep : (RatFun.denomC F).Separable := (hQsep.of_dvd hdiv).map
  have hV : (atomField D).Vpp = F := present_eval F
  rw [hV]
  intro a ha
  exact Polynomial.count_roots_le_one hsep a

#print axioms atom_poles_simple
end CatalanCore.Uniform.Decay.Machine.Lowner


