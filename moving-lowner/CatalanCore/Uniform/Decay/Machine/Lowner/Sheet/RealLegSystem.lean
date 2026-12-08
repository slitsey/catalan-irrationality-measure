module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealGeometry

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex

/-- One real-axis system for affine gaps and quadratic-ended variable bands.
Only the ordered real geometry enters the finite-system construction. -/
noncomputable def realLegSystem {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (L : Fin n → AnalyticLeg) (h : Fin n → ℂ → ℂ)
    (hh : ∀ i, DifferentiableOn ℂ (h i) (L i).W)
    (hstart : ∀ i, (L i).γ 0 = (x i.castSucc : ℂ))
    (hfinish : ∀ i, (L i).γ 1 = (x i.succ : ℂ))
    (hrange : ∀ i z, z ∈ (L i).range → z.im = 0 ∧ z.re ∈ Icc (x i.castSucc) (x i.succ))
    (harc : ∀ i z, z ∈ (L i).arc → z.im = 0 ∧ z.re ∈ Ioo (x i.castSucc) (x i.succ)) : LegSystem (Fin n) where
  L := L
  h := h
  hh := hh
  Sg := Complex.ofReal '' Set.range x
  Sg_finite := (Set.finite_range x).image _
  ends := by
    intro i
    constructor
    · exact ⟨x i.castSucc,⟨i.castSucc,rfl⟩,(hstart i).symm⟩
    · exact ⟨x i.succ,⟨i.succ,rfl⟩,(hfinish i).symm⟩
  arc_Sg := by
    intro i
    apply Set.disjoint_left.mpr
    rintro z hz ⟨r,⟨k,rfl⟩,rfl⟩
    have hi := (harc i _ hz).2
    simp only [ofReal_re] at hi
    have h1 := hx.lt_iff_lt.mp hi.1
    have h2 := hx.lt_iff_lt.mp hi.2
    change i.val < k.val at h1
    change k.val < i.val+1 at h2
    omega
  arc_disj := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hz hw
    have hi := (harc i z hz).2
    have hj := (hrange j z hw).2
    rcases lt_or_gt_of_ne hij with h | h
    · have hle : i.succ ≤ j.castSucc := by
        change i.val < j.val at h
        change i.val+1 ≤ j.val
        omega
      have hh := hx.monotone hle
      linarith [hi.2,hj.1]
    · have hle : j.succ ≤ i.castSucc := by
        change j.val < i.val at h
        change j.val+1 ≤ i.val
        omega
      have hh := hx.monotone hle
      linarith [hi.1,hj.2]

 theorem realLegSystem_supp_real {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (L : Fin n → AnalyticLeg) (h : Fin n → ℂ → ℂ) (hh hstart hfinish hrange harc)
    {z : ℂ} (hz : z ∈ (realLegSystem x hx L h hh hstart hfinish hrange harc).supp) : z.im = 0 := by
  rcases hz with hz | hz
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact (hrange i z hi).1
  · obtain ⟨r,hr,rfl⟩ := hz
    exact ofReal_im r

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.realLegSystem
