module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.ConfigurationGeometry
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Grouped
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Jet
open ClassDPhysicalPaths
open CatalanLambda.Decay (cexpr)
open scoped BigOperators

theorem helper_row_det_bound (D : ClassDRationalDesign) (x : ℝ) (γ : ℝ → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hpos : ∀ t > (0 : ℝ), 0 < (γ t).im)
    (hcone : ∀ t ≥ (0 : ℝ), |(γ t).re - x| ≤ B * |(γ t).im|) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      ∀ n : ℕ, 0 < n → ∀ r k : ℕ, ∀ s : Fin k → ℕ, Function.Injective s →
      ∀ q : Fin k → ArcLabel D, (∀ l, arcActive D x n r (q l)) →
      ‖(Matrix.of fun i l => arcRows D γ n (s i) (q l)).det‖ ≤
        Real.exp ((k : ℝ) * (c₁ + c₂ * Real.log ((k : ℝ) + 1))) *
          ‖cexpr (fun l => configHelper D γ x n (q l)) (fun i => (s i : ℂ))‖ := by
  classical
  obtain ⟨a, ha, hleft⟩ := exists_center_left D
  obtain ⟨H, hH, hcoef⟩ := groupedResidueCoeff_bound D
  let g : ℝ := 1 / helperDenom D
  let d : ℝ := 1 / (B + 1)
  have hg : 0 < g := by dsimp [g, helperDenom]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨c₁, c₂, hc₁, hc₂, hj⟩ := finite_jet_cauchy_bound D.jetOrder H 5 g d a hH (by norm_num) hg hd ha
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  intro n hn r k s hs q hq
  let head : Fin k → Prop := fun l => isResidue (q l) = true
  let X : Fin k → ℂ := fun l => arcCenter D γ n (q l)
  let Y : Fin k → ℂ := fun l => configHelper D γ x n (q l)
  let A : Fin k → Fin (D.jetOrder + 1) → ℂ := fun l =>
    Sum.elim (fun _ _ => 0) (groupedResidueCoeff D) (q l)
  have hrows (t : ℕ) (l : Fin k) : jetRowFinite head D.jetOrder X Y A t l = arcRows D γ n t (q l) := by
    simpa only [head, X, Y, A, jetRowFinite] using (arcRows_eq_jet D γ x n t (q l)).symm
  have hcenter (l : Fin k) (hl : head l) : (X l).im = 0 ∧ (X l).re ≤ -a := by
    rcases he : q l with u | v
    · simp [head, he, isResidue] at hl
    · exact ⟨by simp [X, he, arcCenter, groupedResidueCenter],
        by simpa only [X, he, arcCenter, Sum.elim_inr] using hleft v⟩
  have hreal (l : Fin k) (hl : head l) : (Y l).im = 0 := by
    rcases he : q l with u | v
    · simp [head, he, isResidue] at hl
    · simp [Y, he, configHelper, helperPoint]
  have hdisp (l : Fin k) (hl : head l) : ‖X l - Y l‖ ≤ 5 := by
    rcases he : q l with u | v
    · simp [head, he, isResidue] at hl
    · simpa only [X, Y, he, arcCenter, configHelper, Sum.elim_inr] using helper_displacement D ((n : ℝ) * x) v
  have hA (l : Fin k) (hl : head l) (j : Fin (D.jetOrder + 1)) : ‖A l j‖ ≤ H := by
    rcases he : q l with u | v
    · simp [head, he, isResidue] at hl
    · simpa [A, he] using hcoef v j
  have hplain (l : Fin k) (hl : ¬head l) : X l = Y l := by
    rcases he : q l with u | v
    · simp only [X, Y, he, arcCenter, configHelper, Sum.elim_inl]
    · simp [head, he, isResidue] at hl
  have hsep (l l' : Fin k) (hl : head l) (hl' : head l') (hne : Y l ≠ Y l') : g ≤ ‖Y l - Y l'‖ := by
    rcases he : q l with u | v
    · simp [head, he, isResidue] at hl
    · rcases he' : q l' with u' | v'
      · simp [head, he', isResidue] at hl'
      · have hv : v ≠ v' := fun hh => hne (by simp [Y, he, he', hh])
        simpa only [Y, configHelper, he, he', Sum.elim_inr, g] using helper_radius_gap D ((n : ℝ) * x) hv
  have hgap (l l' : Fin k) (hl : head l) (hl' : ¬head l') : d ≤ ‖Y l - Y l'‖ := by
    rcases he : q l with u | v
    · simp [head, he, isResidue] at hl
    · rcases he' : q l' with u' | v'
      · have hact : arcActive D x n r (Sum.inl u') := by simpa only [he'] using hq l'
        simpa only [d, Y, configHelper, he, he', Sum.elim_inr, Sum.elim_inl, arcCenter] using
          config_contour_gap D γ x hB hcone hn r v u' hact
      · simp [head, he', isResidue] at hl'
  have hnode (l : Fin k) (t : ℕ) : Y l ≠ (t : ℂ) :=
    configHelper_ne_node D γ x hpos hn r (q l) (hq l) t
  have hcollision (l l' : Fin k) (he : Y l = Y l') (t : ℕ) :
      jetRowFinite head D.jetOrder X Y A t l = jetRowFinite head D.jetOrder X Y A t l' := by
    rw [hrows, hrows]
    exact configHelper_rows_eq D γ x hB hcone hn r (q l) (q l') (hq l) (hq l') he t
  have hj' := hj head X Y A hcenter hreal hdisp hA hplain hsep hgap hnode hcollision k s hs (fun l => l)
  simpa only [hrows, Y] using hj'

#print axioms helper_row_det_bound
end CatalanCore.Uniform.Decay.Machine.Lowner.Grouped


