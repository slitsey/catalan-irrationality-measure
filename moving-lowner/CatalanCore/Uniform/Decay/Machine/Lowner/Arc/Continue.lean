module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Chart

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc

open Set Filter Topology

/-- At a finite upper bound of the reached parameters, the lift eventually avoids
any inverse chart centered at that level. Otherwise that chart extends the lift. -/
theorem maximalLift_avoids_chart
    {W : ℂ → ℂ} (hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0)
    (s : Seed W) {B : ℝ} (hB : ∀ t ∈ reach s, t ≤ B)
    {z : Locus W} (hz : W z.val = (B : ℂ) * Complex.I) (c : LevelChart W z) :
    ∀ t ∈ reach s, c.lower < t → (maximalLift s t).val ∉ c.neighborhood := by
  intro t ht hat hmem
  obtain ⟨T, p, htp⟩ := ht
  have hT : T ≤ B := by
    by_contra h
    have hBT : B < T := lt_of_not_ge h
    have htB : t ≤ B := hB t ⟨T, p, htp⟩
    have hm : (B + T) / 2 ∈ reach s :=
      ⟨T, p, by constructor <;> linarith [htp.1]⟩
    have := hB _ hm
    linarith
  have hcenter : B ∈ Ioo c.lower c.upper := by
    simpa [hz] using c.center_mem
  have htl : W (maximalLift s t).val = (t : ℂ) * Complex.I :=
    maximalLift_level hW hreg ⟨T, p, htp⟩
  have hct : (W (maximalLift s t).val).im ∈ Ioo c.lower c.upper := by
    simpa [htl] using (show t ∈ Ioo c.lower c.upper from
      ⟨hat, htp.2.trans_le (hT.trans hcenter.2.le)⟩)
  have he : p.map t = c.map t := by
    have hi := c.inverse (maximalLift s t) hmem hct
    simp only [htl, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at hi
    exact (maximalLift_eq hW hreg p htp).symm.trans hi.symm
  obtain ⟨q⟩ := p.extend hW hreg c.lower_pos (hat.trans htp.2)
    (hT.trans_lt hcenter.2) c.map c.continuous c.level ⟨hat, htp.2⟩ he
  have hm : (B + c.upper) / 2 ∈ reach s :=
    ⟨c.upper, q, by constructor <;> linarith [htp.1, htp.2, hcenter.2]⟩
  have := hB _ hm
  linarith [hcenter.2]

/-- A regular point at the endpoint height is excluded from the limit set. -/
theorem maximalLift_avoids_regular
    {W : ℂ → ℂ} (hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0)
    (s : Seed W) {B : ℝ} (hB : ∀ t ∈ reach s, t ≤ B)
    {z : Locus W} (hz : W z.val = (B : ℂ) * Complex.I) :
    ∃ a < B, ∃ U ∈ 𝓝 z.val,
      ∀ t ∈ reach s, a < t → (maximalLift s t).val ∉ U := by
  obtain ⟨c⟩ := exists_levelChart z (hW _ z.property) (hreg _ z.property)
  refine ⟨c.lower, ?_, c.neighborhood,
    c.open_neighborhood.mem_nhds c.mem_neighborhood,
    maximalLift_avoids_chart hW hreg s hB hz c⟩
  simpa [hz] using c.center_mem.1

#print axioms maximalLift_avoids_regular

end CatalanCore.Uniform.Decay.Machine.Lowner.Arc

