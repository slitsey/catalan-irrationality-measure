module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.LowerConnectionDisc
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.LocalAssembly
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem ExactFrame.restrict {U V : Set ℂ} {p : Beta.Tuple} {t χ : ℂ} {F : ℂ → Mat}
    (hF : ExactFrame U p t χ F) (hV : IsOpen V) (hVU : V ⊆ U) : ExactFrame V p t χ F := by
  refine ⟨hV,⟨fun h => hF.regular.1 (hVU h),fun h => hF.regular.2.1 (hVU h),
    fun h => hF.regular.2.2 (hVU h)⟩,fun z hz => hF.unit z (hVU hz),
    hF.holo.mono (fun _ hz => ⟨hVU hz.1,hz.2⟩),fun x hx => hF.germ x (hVU hx)⟩

theorem EndDisc.local_from_lower_matching {P : Parameters} (hP : Admissible P) {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) {δ : ℝ} {D : Lenses} (hD : D.Adapted C δ)
    (hLower : ∃ r > (0 : ℝ), r ≤ B.radius ∧ ∀ j : ℕ, ∀ t : ℂ, ‖t‖ = 1 → ∀ χ : ℂ, ∀ o : Offset P,
      ∀ z ∈ ball (endpointCentre C k : ℂ) r, z.im < 0 →
        expectedLowerRaw E j t χ o z*lensMatrix P D j t χ o z*(outer C j z)⁻¹ =
          airyApproximation P D k E.f j (gapPhase C j) t o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ z) :
    ∃ U : Set ℂ, (endpointCentre C k : ℂ) ∈ U ∧ Nonempty (Local P C δ D U) := by
  obtain ⟨rE,hrE,hrEB,hExact⟩ := B.corrected_finite_exact_disc
  obtain ⟨rA,hrA,hrAB,hApprox⟩ := B.airy_approximation_limit hP hD
  obtain ⟨rU,hrU,hrUB,hUpper⟩ := B.upper_matching_disc hP hD
  obtain ⟨rR,hrR,hrRB,hRaw⟩ := B.lower_raw_frame_disc hP hD
  obtain ⟨rL,hrL,hrLB,hLow⟩ := hLower
  let r := min rE (min rA (min rU (min rR rL)))
  have hr : 0 < r := lt_min hrE (lt_min hrA (lt_min hrU (lt_min hrR hrL)))
  have hE : r ≤ rE := min_le_left _ _
  have hA : r ≤ rA := (min_le_right _ _).trans (min_le_left _ _)
  have hU : r ≤ rU := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hR : r ≤ rR := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hL : r ≤ rL := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hrB : r ≤ B.radius := hE.trans hrEB
  refine ⟨ball (endpointCentre C k : ℂ) r,mem_ball_self hr,?_⟩
  apply (B.shrink r hr hrB).local_of_matching (finiteRawFrame E) 1
  · intro j hj t ht χ _ o
    exact (hExact j (by omega) t ht χ o).restrict isOpen_ball (ball_subset_ball hE)
  · intro K hK hKU ε hε
    have hKA : K ⊆ ball (endpointCentre C k : ℂ) rA \ marked C :=
      fun z hz => ⟨ball_subset_ball hA (hKU hz).1,(hKU hz).2⟩
    filter_upwards [hApprox K hK hKA ε hε] with j hj t ht χ _ o z hz him
    have hzB := (hKU hz).1
    have ht0 : t ≠ 0 := by intro he; simp [he] at ht
    have heq : normalizedFrame P C D (finiteRawFrame E) j t χ o z =
        airyApproximation P D k E.f j (gapPhase C j) t o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ z := by
      by_cases hu : 0 < z.im
      · exact hUpper j t ht0 χ o z (ball_subset_ball hU hzB) hu
      · have hn : z.im < 0 := lt_of_le_of_ne (le_of_not_gt hu) him
        change finiteRawFrame E j t χ o z*lensMatrix P D j t χ o z*(outer C j z)⁻¹ = _
        rw [hRaw j t ht χ o z (ball_subset_ball hR hzB) hn]
        exact hLow j t ht χ o z (ball_subset_ball hL hzB) hn
    rw [heq]
    exact hj (gapPhase C j) t (gapPhase_norm C j) ht o _ z hz him

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
