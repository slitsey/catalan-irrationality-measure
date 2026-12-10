module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Gaps


@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe

noncomputable def charges (g e : ℝ) : List (ℝ × ℝ) := [(-g,-1),(0,-2),(1,1/2),(e,1/2)]

noncomputable def nodeDensity (e t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then 1 else if 1 < t ∧ t < e then 1 / 2 else 0

/-- Values at the finite charge set are fixed to zero, without changing the measure. -/
noncomputable def density (g e j t : ℝ) : ℝ :=
  if t = -g ∨ t = 0 ∨ t = 1 ∨ t = e then 0 else
    1 - (if t < j then -(1 + rightWeight (charges g e) t) else 1 + rightWeight (charges g e) t) + nodeDensity e t

/-- The residue rule proves nonnegativity of the entire prospective real density. -/
theorem density_nonnegative {g e j : ℝ} (hg : 0 < g) (he : 1 < e) (hj : j < -g) (t : ℝ) : 0 ≤ density g e j t := by
  by_cases hcharge : t = -g ∨ t = 0 ∨ t = 1 ∨ t = e
  · simp [density, hcharge]
  · have hne := not_or.mp hcharge
    have ht0 : t ≠ 0 := (not_or.mp hne.2).1
    have ht1 : t ≠ 1 := (not_or.mp (not_or.mp hne.2).2).1
    have hte : t ≠ e := (not_or.mp (not_or.mp hne.2).2).2
    by_cases htj : t < j
    · have htg : t < -g := htj.trans hj
      have hz : t < 0 := by linarith
      have h1 : t < 1 := by linarith
      have he' : t < e := h1.trans he
      norm_num [density, hcharge, htj, rightWeight, charges, nodeDensity,
        htg, hz.not_gt, h1, h1.not_gt, he', hz]
    · by_cases htg : t < -g
      · have hz : t < 0 := by linarith
        have h1 : t < 1 := by linarith
        have he' : t < e := h1.trans he
        norm_num [density, hcharge, htj, rightWeight, charges, nodeDensity,
          htg, hz.not_gt, h1, h1.not_gt, he', hz]
      · by_cases hz : t < 0
        · have h1 : t < 1 := by linarith
          have he' : t < e := h1.trans he
          norm_num [density, hcharge, htj, rightWeight, charges, nodeDensity,
            htg, hz.not_gt, h1, h1.not_gt, he', hz]
        · have hz' : 0 < t := lt_of_le_of_ne (le_of_not_gt hz) (Ne.symm ht0)
          by_cases h1 : t < 1
          · have he' : t < e := h1.trans he
            norm_num [density, hcharge, htj, rightWeight, charges, nodeDensity,
              htg, hz, hz', h1, he']
          · have h1' : 1 < t := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm ht1)
            by_cases he' : t < e
            · norm_num [density, hcharge, htj, rightWeight, charges, nodeDensity,
                htg, hz, hz', h1, h1', he']
            · norm_num [density, hcharge, htj, rightWeight, charges, nodeDensity,
                htg, hz, hz', h1, h1', he']

#print axioms density_nonnegative

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe


