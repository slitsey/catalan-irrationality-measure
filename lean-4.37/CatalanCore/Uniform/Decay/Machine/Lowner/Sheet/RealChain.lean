module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealLegSystem

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex

noncomputable def chainLeg {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x) (i : Fin n) : AnalyticLeg :=
  affineLeg (x i.castSucc) (x i.succ) (hx i.castSucc_lt_succ)

theorem chain_arc_avoids_vertices {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x) (i : Fin n) :
    Disjoint (chainLeg x hx i).arc (Complex.ofReal '' Set.range x) := by
  apply Set.disjoint_left.mpr
  rintro z hz ⟨a,⟨k,rfl⟩,rfl⟩
  have hh := (affine_arc_real (hx i.castSucc_lt_succ) hz).2
  simp only [ofReal_re] at hh
  have h1 : i.castSucc < k := hx.lt_iff_lt.mp hh.1
  have h2 : k < i.succ := hx.lt_iff_lt.mp hh.2
  change i.val < k.val at h1
  change k.val < i.val+1 at h2
  omega

theorem chain_arc_disjoint {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (i j : Fin n) (hij : i ≠ j) : Disjoint (chainLeg x hx i).arc (chainLeg x hx j).range := by
  unfold chainLeg
  apply affine_arc_disjoint_range
  rcases lt_or_gt_of_ne hij with h | h
  · exact Or.inl (hx.monotone (show i.succ ≤ j.castSucc by change i.val < j.val at h; change i.val+1 ≤ j.val; omega))
  · exact Or.inr (hx.monotone (show j.succ ≤ i.castSucc by change j.val < i.val at h; change j.val+1 ≤ i.val; omega))

noncomputable def realChainSystem {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (d : Fin n → ℝ) : LegSystem (Fin n) :=
  realLegSystem x hx (chainLeg x hx)
    (fun i _ => (((x i.succ-x i.castSucc)*d i : ℝ) : ℂ))
    (fun _ => differentiableOn_const _)
    (by intro i; simp [chainLeg,affineLeg])
    (by intro i; simp [chainLeg,affineLeg])
    (fun i z hz => affine_range_real (hx i.castSucc_lt_succ) hz)
    (fun i z hz => affine_arc_real (hx i.castSucc_lt_succ) hz)

theorem realChainSystem_transform {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (d : Fin n → ℝ) (z : ℂ) :
    (realChainSystem x hx d).T z =
      ∑ i : Fin n, d i • (∫ t in x i.castSucc..x i.succ, (z-(t : ℂ))⁻¹) := by
  apply Finset.sum_congr rfl
  intro i hi
  exact affine_leg_transform (x i.castSucc) (x i.succ) (hx i.castSucc_lt_succ) (d i) z

theorem realChainSystem_supp_real {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (d : Fin n → ℝ) {z : ℂ} (hz : z ∈ (realChainSystem x hx d).supp) : z.im = 0 := by
  rcases hz with h | h
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact (affine_range_real (hx i.castSucc_lt_succ) hi).1
  · change z ∈ Complex.ofReal '' Set.range x at h
    obtain ⟨r,hr,rfl⟩ := h
    exact ofReal_im r

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.realChainSystem_transform
