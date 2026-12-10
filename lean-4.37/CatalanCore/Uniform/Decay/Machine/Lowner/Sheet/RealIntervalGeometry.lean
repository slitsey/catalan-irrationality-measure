module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealLegSystem
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.PartitionGeometry
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
/-- An unsorted finite family of distinct adjacent-cut intervals. -/
noncomputable def intervalLegSystem {ι : Type} [Fintype ι]
    (cuts : Finset ℝ) (iv : ι → ℝ × ℝ) (hinj : Function.Injective iv)
    (he : ∀ i, (iv i).1 ∈ cuts ∧ (iv i).2 ∈ cuts)
    (hc : ∀ i q, q ∈ cuts → q ≤ (iv i).1 ∨ (iv i).2 ≤ q)
    (L : ι → AnalyticLeg) (h : ι → ℂ → ℂ)
    (hh : ∀ i, DifferentiableOn ℂ (h i) (L i).W)
    (hstart : ∀ i, (L i).γ 0 = ((iv i).1 : ℂ))
    (hfinish : ∀ i, (L i).γ 1 = ((iv i).2 : ℂ))
    (hrange : ∀ i z, z ∈ (L i).range → z.im = 0 ∧ z.re ∈ Icc (iv i).1 (iv i).2)
    (harc : ∀ i z, z ∈ (L i).arc → z.im = 0 ∧ z.re ∈ Ioo (iv i).1 (iv i).2) : LegSystem ι where
  L := L
  h := h
  hh := hh
  Sg := Complex.ofReal '' (cuts : Set ℝ)
  Sg_finite := cuts.finite_toSet.image _
  ends := fun i => ⟨⟨_,(he i).1,(hstart i).symm⟩,⟨_,(he i).2,(hfinish i).symm⟩⟩
  arc_Sg := by
    intro i
    apply Set.disjoint_left.mpr
    rintro z hz ⟨r,hr,rfl⟩
    have hx := (harc i _ hz).2
    simp only [ofReal_re] at hx
    rcases hc i r hr with hh | hh <;> linarith [hx.1,hx.2]
  arc_disj := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hz hw
    have hi := (harc i z hz).2
    have hj := (hrange j z hw).2
    have hn : z.re ∉ cuts := by
      intro hz
      rcases hc i z.re hz with hh | hh <;> linarith [hi.1,hi.2]
    have hj' : z.re ∈ Ioo (iv j).1 (iv j).2 :=
      ⟨lt_of_le_of_ne hj.1 (by intro heq; exact hn (heq ▸ (he j).1)),
       lt_of_le_of_ne hj.2 (by intro heq; exact hn (heq.symm ▸ (he j).2))⟩
    exact hij (hinj (NumbersAux.adjacent_pair_unique cuts (he i) (he j) hi hj' (hc i) (hc j)))

theorem intervalLegSystem_supp_real {ι : Type} [Fintype ι]
    (cuts : Finset ℝ) (iv : ι → ℝ × ℝ) (hinj he hc L h hh hstart hfinish hrange harc)
    {z : ℂ} (hz : z ∈ (intervalLegSystem cuts iv hinj he hc L h hh hstart hfinish hrange harc).supp) : z.im = 0 := by
  rcases hz with hz | hz
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact (hrange i z hi).1
  · obtain ⟨r,hr,rfl⟩ := hz
    exact ofReal_im r
#print axioms intervalLegSystem
end CatalanCore.Uniform.Decay.Machine.LownerSheet
