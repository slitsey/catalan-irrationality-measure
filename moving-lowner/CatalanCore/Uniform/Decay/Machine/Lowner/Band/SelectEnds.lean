module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.FourEnds

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem nonnegative_end_height {W : ℂ → ℂ} {p : OnePoint ℂ} {τ : ℝ}
    (hc : MapClusterPt p (cocompact Upper ⊓ 𝓟 (positiveUpper W)) sphereEmbed)
    (ht : Tendsto (fun q : Upper => ((W q.val).im : WithTop ℝ)) (endFilter W p) (𝓝 (τ : WithTop ℝ))) :
    0 ≤ τ := by
  let F := cocompact Upper ⊓ 𝓟 (positiveUpper W)
  let H := comap sphereEmbed (𝓝 p) ⊓ F
  haveI : NeBot H := by
    apply (map_neBot_iff sphereEmbed).mp
    rw [Filter.push_pull']
    exact hc
  have hle : H ≤ endFilter W p := le_inf inf_le_left (inf_le_right.trans inf_le_right)
  haveI : NeBot (endFilter W p) := neBot_of_le hle
  have hp : ∀ᶠ q in endFilter W p, 0 ≤ ((W q.val).im : WithTop ℝ) := by
    have hh : ∀ᶠ q in endFilter W p, q ∈ positiveUpper W :=
      (Filter.eventually_mem_principal _).filter_mono inf_le_right
    filter_upwards [hh] with q hq
    exact_mod_cast hq.2.le
  have hh : (0 : WithTop ℝ) ≤ (τ : WithTop ℝ) := ge_of_tendsto ht hp
  exact_mod_cast hh

theorem three_ends_of_nonzero_pair {W : ℂ → ℂ} {j τ : ℝ} (hj : 0 < j)
    (E : FiniteEnds W 4) (hpoint : E.point = fourEndPoints j)
    (hheight : E.height = fourEndHeights τ) (hτ : τ ≠ 0) :
    ∃ j' : ℝ, ∃ A : Arc.Ends W (OnePoint ℂ),
      (j' = j ∨ j' = -j⁻¹) ∧ A.embed = sphereEmbed ∧ A.point = spherePoints j' ∧
      A.height 0 = ((|τ| : ℝ) : WithTop ℝ) ∧ A.height 1 = ⊤ ∧ A.height 2 = ⊤ := by
  let js := if 0 < τ then j else -j⁻¹
  have hjs : js ≠ 0 := by
    dsimp only [js]
    split_ifs
    · exact hj.ne'
    · exact neg_ne_zero.mpr (inv_ne_zero hj.ne')
  have hp0 : E.point 0 = OnePoint.infty := by rw [hpoint]; rfl
  have hp1 : E.point 1 = ((0 : ℂ) : OnePoint ℂ) := by rw [hpoint]; rfl
  have hp2 : E.point 2 = ((j : ℂ) : OnePoint ℂ) := by rw [hpoint]; rfl
  have hp3 : E.point 3 = ((-j⁻¹ : ℝ) : ℂ) := by rw [hpoint]; rfl
  have hh0 : E.height 0 = ⊤ := by rw [hheight]; rfl
  have hh1 : E.height 1 = ⊤ := by rw [hheight]; rfl
  have hh2 : E.height 2 = (τ : WithTop ℝ) := by rw [hheight]; rfl
  have hh3 : E.height 3 = ((-τ : ℝ) : WithTop ℝ) := by rw [hheight]; rfl
  have hl0 := E.height_limit 0
  have hl1 := E.height_limit 1
  have hl2 := E.height_limit 2
  have hl3 := E.height_limit 3
  rw [hp0,hh0] at hl0
  rw [hp1,hh1] at hl1
  rw [hp2,hh2] at hl2
  rw [hp3,hh3] at hl3
  have hi0 := E.local_injective 0
  have hi1 := E.local_injective 1
  have hi2 := E.local_injective 2
  have hi3 := E.local_injective 3
  rw [hp0] at hi0
  rw [hp1] at hi1
  rw [hp2] at hi2
  rw [hp3] at hi3
  let heights : Fin 3 → WithTop ℝ := ![((|τ| : ℝ) : WithTop ℝ),⊤,⊤]
  let A : Arc.Ends W (OnePoint ℂ) := {
    embed := sphereEmbed
    continuous_embed := sphereEmbed_continuous
    point := spherePoints js
    point_injective := spherePoints_injective hjs
    exhaustion := by
      intro x hc
      have hc' : MapClusterPt x (cocompact Upper ⊓ 𝓟 (positiveUpper W)) sphereEmbed := by
        simpa only [positiveUpper_eq_arc] using hc
      obtain ⟨e,he⟩ := E.exhaustion x hc'
      fin_cases e
      · refine ⟨1,?_⟩
        change E.point 0 = x at he
        rw [hp0] at he
        simpa [spherePoints] using he
      · refine ⟨2,?_⟩
        change E.point 1 = x at he
        rw [hp1] at he
        simpa [spherePoints] using he
      · change E.point 2 = x at he
        rw [hp2] at he
        by_cases hpos : 0 < τ
        · exact ⟨0,by simpa [spherePoints,js,hpos] using he⟩
        · have hn : τ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hτ
          have hh := nonnegative_end_height (he.symm ▸ hc') hl2
          exact False.elim (not_le_of_gt hn hh)
      · change E.point 3 = x at he
        rw [hp3] at he
        by_cases hpos : 0 < τ
        · have hh := nonnegative_end_height (he.symm ▸ hc') hl3
          exact False.elim (not_le_of_gt (neg_neg_of_pos hpos) hh)
        · exact ⟨0,by simpa [spherePoints,js,hpos] using he⟩
    height := heights
    height_limit := by
      intro e
      fin_cases e
      · by_cases hpos : 0 < τ
        · simpa [spherePoints,heights,js,hpos,abs_of_pos hpos,endFilter,positiveUpper_eq_arc] using hl2
        · have hn : τ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hτ
          simpa [spherePoints,heights,js,hpos,abs_of_neg hn,endFilter,positiveUpper_eq_arc] using hl3
      · simpa [spherePoints,heights,positiveUpper_eq_arc] using hl0
      · simpa [spherePoints,heights,positiveUpper_eq_arc] using hl1
    local_injective := by
      intro e
      fin_cases e
      · by_cases hpos : 0 < τ
        · simpa [spherePoints,js,hpos] using hi2
        · simpa [spherePoints,js,hpos] using hi3
      · simpa [spherePoints] using hi0
      · simpa [spherePoints] using hi1 }
  refine ⟨js,A,?_,rfl,rfl,rfl,rfl,rfl⟩
  dsimp only [js]
  split_ifs <;> simp

theorem three_ends_of_four {W : ℂ → ℂ} {j τ : ℝ} (hj : 0 < j)
    (E : FiniteEnds W 4) (hpoint : E.point = fourEndPoints j)
    (hheight : E.height = fourEndHeights τ)
    (hhol : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ Arc.PositiveLocus W, deriv W z ≠ 0)
    (horder : analyticOrderAt W I = 3) :
    ∃ j' : ℝ, ∃ A : Arc.Ends W (OnePoint ℂ),
      (j' = j ∨ j' = -j⁻¹) ∧ A.embed = sphereEmbed ∧ A.point = spherePoints j' ∧
      A.height 0 = ((|τ| : ℝ) : WithTop ℝ) ∧ A.height 1 = ⊤ ∧ A.height 2 = ⊤ := by
  obtain ⟨S⟩ := Arc.exists_threeSeeds (by simp : 0 < (I : ℂ).im) (hhol I (by simp)) horder
  have h2 : E.height 2 = (τ : WithTop ℝ) := by rw [hheight]; rfl
  have h3 : E.height 3 = ((-τ : ℝ) : WithTop ℝ) := by rw [hheight]; rfl
  have hτ := E.four_end_height_nonzero hhol hreg S h2 h3
  exact three_ends_of_nonzero_pair hj E hpoint hheight hτ

#print axioms three_ends_of_four

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
