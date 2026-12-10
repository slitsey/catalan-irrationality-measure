module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Contour
public import CatalanCore.Uniform.Decay.Machine.Lowner.EP

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class

/-- Every support is one ordered interval, every site is ordinary, and every lattice step is positive. -/
theorem coset_geometry (D : ClassDRationalDesign) (x₀ : ℝ) (cs : Coset)
    (hcs : cs ∈ helperCosets D ++ probeCosets D) :
    cs.jetOrd = 0 ∧ 0 < cs.step ∧ ∃ a b : Endpoint, cs.support = [(a,b)] ∧
      a.val (resolve D x₀) ≤ b.val (resolve D x₀) := by
  rcases List.mem_append.mp hcs with h | h
  · unfold helperCosets at h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    let j := ((Fintype.equivFin (Helper D)).symm i).1
    refine ⟨rfl,by norm_num,Endpoint.place (1+j.val),Endpoint.place (1+D.poleCount+j.val),rfl,?_⟩
    change resolve D x₀ (1+j.val) ≤ resolve D x₀ (1+D.poleCount+j.val)
    rw [resolve_lo,resolve_hi]
    exact min_le_max
  · unfold probeCosets at h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    let B := D.blocks.common.block j
    refine ⟨rfl,B.hd,Endpoint.rational B.u,Endpoint.rational B.v,rfl,?_⟩
    change (B.u : ℝ) ≤ B.v
    exact Rat.cast_le.mpr B.huv.le

/-- The charge and physical image simplify uniformly for this type. -/
@[simp] theorem chargeR_eq_one (D : ClassDRationalDesign) (p : Fin (ep D).nPl) (k : Fin (ep D).nSp) :
    (ep D).chargeR p k = 1 := by
  change ((1 : ℚ) : ℝ) = 1
  norm_num
@[simp] theorem image_eq_fst (D : ClassDRationalDesign) (p : Fin (ep D).nPl) (k : Fin (ep D).nSp) (s : Site) :
    (ep D).image p k s = s.1 := rfl

theorem coset_atomField (D : ClassDRationalDesign) (cs : Coset)
    (hcs : cs ∈ helperCosets D ++ probeCosets D) : cs.atomField = atomField D := by
  rcases List.mem_append.mp hcs with h | h
  · unfold helperCosets at h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    rfl
  · unfold probeCosets at h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    rfl

/-- The density in the capacity is exactly the inverse step of the corresponding coset. -/
theorem capacity_integral_eq (D : ClassDRationalDesign) (pt : ℕ → ℝ) (f : ℝ → ℝ) :
    ((capacity D).map fun p => (p.dens : ℝ) * ∫ t in p.lo.val pt..p.hi.val pt, f t).sum =
      ((helperCosets D ++ probeCosets D).map fun cs =>
        (cs.step : ℝ)⁻¹ * (cs.support.map fun iv => ∫ t in iv.1.val pt..iv.2.val pt, f t).sum).sum := by
  simp [capacity,helperCosets,probeCosets,frozenBlocks,Function.comp_def,Rat.cast_div,div_eq_mul_inv]

#print axioms coset_geometry
#print axioms capacity_integral_eq
end CatalanCore.Uniform.Decay.Machine.Lowner

