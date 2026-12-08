module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Transport
public import CatalanCore.Uniform.Content.Generic.UR.LownerHigherArmCarrierNV
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open scoped BigOperators

/-- The same poles, nodes and heads, with other weights (zero allowed). -/
noncomputable def reweight (D : ClassDRationalDesign) (w : Fin D.poleCount → ℚ)
    (hw : (∑ j, (if (D.pole j).order = 1 then w j else 0)) = 0) : ClassDRationalDesign :=
  let pole : Fin D.poleCount → ClassDPole := fun j => {D.pole j with weight := w j}
  { centre := ∑ j, ∑' k : ℕ, ((pole j).diagonalTerm k : ℝ)
    stride := D.stride
    stride_pos := D.stride_pos
    geometry := D.geometry
    value := fun r i => ∑ j, ∑ k ∈ Finset.range i, (pole j).increment r k
    diagonal := fun r i => ∑ j, ∑ k ∈ Finset.range (i + (pole j).head r), (pole j).diagonalTerm k
    depth := D.depth
    depthBound := D.depthBound
    depth_le := D.depth_le
    poleCount := D.poleCount
    pole := pole
    blocks := D.blocks
    geometry_eq := D.geometry_eq
    pole_balance := hw
    head_close := D.head_close
    value_eq := fun _ _ => rfl
    diagonal_eq := fun _ _ => rfl
    centre_eq := rfl }

/-- The energy problem does not see the weights, so one curve serves them all. -/
noncomputable def SolvingCurve.reweight {D : ClassDRationalDesign} {rate rho : ℝ}
    (P : SolvingCurve D rate rho) (w : Fin D.poleCount → ℚ)
    (hw : (∑ j, (if (D.pole j).order = 1 then w j else 0)) = 0) :
    SolvingCurve (Rows.reweight D w hw) rate rho :=
  P.rebase rfl rfl (fun _ _ => Iff.rfl) rfl

/-- A sum over the collected terms, as a list sum. -/
theorem sum_collected {M : Type*} [AddCommMonoid M] (F : TranslatedArmDesign)
    (f : ℚ × ℕ × ℚ → M) :
    (∑ j : Fin F.collectedTerms.length, f (armCarrierTerm F j)) = (F.collectedTerms.map f).sum := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]

theorem classDDesign_ext {D E : ClassDDesign} (h₁ : D.centre = E.centre) (h₂ : D.stride = E.stride)
    (h₃ : D.geometry = E.geometry) (h₄ : D.value = E.value) (h₅ : D.diagonal = E.diagonal)
    (h₆ : D.depth = E.depth) (h₇ : D.depthBound = E.depthBound) : D = E := by
  cases D
  cases E
  simp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rfl

/-- One curve proves the decay of every design with the same motion whose terms are those of `F`
with the weights `g` (a zero weight may drop a term). -/
theorem decay_of_reweight (tF tG : List (ℚ × ℕ × ℚ)) (m : List TranslatedArmMode) (st dp : ℕ)
    (hF : (⟨tF,m,st,dp⟩ : TranslatedArmDesign).Covers) (hG : (⟨tG,m,st,dp⟩ : TranslatedArmDesign).Covers)
    (lF : ArmCarrierLattice ⟨tF,m,st,dp⟩) (lG : ArmCarrierLattice ⟨tG,m,st,dp⟩)
    (g : ℚ × ℕ × ℚ → ℚ)
    (htQ : ∀ f : ℚ → ℕ → ℚ,
      ((⟨tF,m,st,dp⟩ : TranslatedArmDesign).collectedTerms.map fun t => g t * f t.1 t.2.1).sum =
        ((⟨tG,m,st,dp⟩ : TranslatedArmDesign).collectedTerms.map fun t => t.2.2 * f t.1 t.2.1).sum)
    (htR : ∀ f : ℚ → ℕ → ℝ,
      ((⟨tF,m,st,dp⟩ : TranslatedArmDesign).collectedTerms.map fun t => (g t : ℝ) * f t.1 t.2.1).sum =
        ((⟨tG,m,st,dp⟩ : TranslatedArmDesign).collectedTerms.map fun t => (t.2.2 : ℝ) * f t.1 t.2.1).sum)
    {rate rho : ℝ} (P : SolvingCurve (armRationalCarrier ⟨tF,m,st,dp⟩ hF lF) rate rho) :
    HasScaledDecayD (classDPositiveFamily (armClassDCarrier ⟨tG,m,st,dp⟩ hG lG))
      (armClassDCarrier ⟨tG,m,st,dp⟩ hG lG).nativeScale 2 rate rho := by
  let F : TranslatedArmDesign := ⟨tF,m,st,dp⟩
  let G : TranslatedArmDesign := ⟨tG,m,st,dp⟩
  let w : Fin (armRationalCarrier F hF lF).poleCount → ℚ := fun j => g (armCarrierTerm F j)
  have hw : (∑ j, (if ((armRationalCarrier F hF lF).pole j).order = 1 then w j else 0)) = 0 := by
    have h₁ : (∑ j, (if ((armRationalCarrier F hF lF).pole j).order = 1 then w j else 0)) =
        (F.collectedTerms.map fun t => g t * (if t.2.1 = 1 then 1 else 0)).sum := by
      rw [← sum_collected F fun t => g t * (if t.2.1 = 1 then 1 else 0)]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (if (armCarrierTerm F j).2.1 = 1 then g (armCarrierTerm F j) else 0) = _
      split_ifs <;> simp
    have h₂ : (∑ j, (if ((armRationalCarrier G hG lG).pole j).order = 1 then
        ((armRationalCarrier G hG lG).pole j).weight else 0)) =
        (G.collectedTerms.map fun t => t.2.2 * (if t.2.1 = 1 then 1 else 0)).sum := by
      rw [← sum_collected G fun t => t.2.2 * (if t.2.1 = 1 then 1 else 0)]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (if (armCarrierTerm G j).2.1 = 1 then (armCarrierTerm G j).2.2 else 0) = _
      split_ifs <;> simp
    rw [h₁, htQ fun _ n => if n = 1 then 1 else 0, ← h₂]
    exact (armRationalCarrier G hG lG).pole_balance
  have hQ (f : ℚ → ℕ → ℚ) : (∑ j : Fin F.collectedTerms.length,
      g (armCarrierTerm F j) * f (armCarrierTerm F j).1 (armCarrierTerm F j).2.1) =
      ∑ j : Fin G.collectedTerms.length,
        (armCarrierTerm G j).2.2 * f (armCarrierTerm G j).1 (armCarrierTerm G j).2.1 :=
    (sum_collected F fun t => g t * f t.1 t.2.1).trans
      ((htQ f).trans (sum_collected G fun t => t.2.2 * f t.1 t.2.1).symm)
  have hR (f : ℚ → ℕ → ℝ) : (∑ j : Fin F.collectedTerms.length,
      (g (armCarrierTerm F j) : ℝ) * f (armCarrierTerm F j).1 (armCarrierTerm F j).2.1) =
      ∑ j : Fin G.collectedTerms.length,
        ((armCarrierTerm G j).2.2 : ℝ) * f (armCarrierTerm G j).1 (armCarrierTerm G j).2.1 :=
    (sum_collected F fun t => (g t : ℝ) * f t.1 t.2.1).trans
      ((htR f).trans (sum_collected G fun t => (t.2.2 : ℝ) * f t.1 t.2.1).symm)
  have hcentre (c : ℚ) (n : ℕ) (s : ℚ) :
      (∑' k : ℕ, (((n : ℚ) * c / ((k : ℚ) + s) ^ (n + 1) : ℚ) : ℝ)) =
        (c : ℝ) * ∑' k : ℕ, ((n : ℝ) / ((k : ℝ) + (s : ℝ)) ^ (n + 1)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    push_cast
    ring
  have hvalue (c : ℚ) (n h i : ℕ) (s : ℚ) :
      (∑ k ∈ Finset.range i, c / (((k + h : ℕ) : ℚ) + s) ^ n) =
        c * ∑ k ∈ Finset.range i, 1 / (((k + h : ℕ) : ℚ) + s) ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (mul_one_div _ _).symm
  have hdiag (c : ℚ) (n m : ℕ) (s : ℚ) :
      (∑ k ∈ Finset.range m, (n : ℚ) * c / ((k : ℚ) + s) ^ (n + 1)) =
        c * ∑ k ∈ Finset.range m, (n : ℚ) / ((k : ℚ) + s) ^ (n + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hD : (reweight (armRationalCarrier F hF lF) w hw).toClassDDesign = armClassDCarrier G hG lG := by
    apply classDDesign_ext
    · change (∑ j : Fin F.collectedTerms.length, ∑' k : ℕ,
          (((((armCarrierTerm F j).2.1 : ℚ) * g (armCarrierTerm F j) /
            ((k : ℚ) + (armCarrierTerm F j).1) ^ ((armCarrierTerm F j).2.1 + 1) : ℚ)) : ℝ)) =
        ∑ j : Fin G.collectedTerms.length, ∑' k : ℕ,
          (((((armCarrierTerm G j).2.1 : ℚ) * (armCarrierTerm G j).2.2 /
            ((k : ℚ) + (armCarrierTerm G j).1) ^ ((armCarrierTerm G j).2.1 + 1) : ℚ)) : ℝ)
      simp only [hcentre]
      exact hR fun s n => ∑' k : ℕ, ((n : ℝ) / ((k : ℝ) + (s : ℝ)) ^ (n + 1))
    · rfl
    · rfl
    · funext r i
      change (∑ j : Fin F.collectedTerms.length, ∑ k ∈ Finset.range i,
          g (armCarrierTerm F j) / (((k + armModeMoveAt (armCarrierMode F) (st * r)
            (armCarrierTerm F j).1 : ℕ) : ℚ) + (armCarrierTerm F j).1) ^ (armCarrierTerm F j).2.1) =
        ∑ j : Fin G.collectedTerms.length, ∑ k ∈ Finset.range i,
          (armCarrierTerm G j).2.2 / (((k + armModeMoveAt (armCarrierMode F) (st * r)
            (armCarrierTerm G j).1 : ℕ) : ℚ) + (armCarrierTerm G j).1) ^ (armCarrierTerm G j).2.1
      refine (Finset.sum_congr rfl fun j _ => hvalue _ _ _ _ _).trans
        (Eq.trans ?_ (Finset.sum_congr rfl fun j _ => (hvalue _ _ _ _ _).symm))
      exact hQ fun s n => ∑ k ∈ Finset.range i,
        1 / (((k + armModeMoveAt (armCarrierMode F) (st * r) s : ℕ) : ℚ) + s) ^ n
    · funext r i
      change (∑ j : Fin F.collectedTerms.length, ∑ k ∈ Finset.range
            (i + armModeMoveAt (armCarrierMode F) (st * r) (armCarrierTerm F j).1),
          ((armCarrierTerm F j).2.1 : ℚ) * g (armCarrierTerm F j) /
            ((k : ℚ) + (armCarrierTerm F j).1) ^ ((armCarrierTerm F j).2.1 + 1)) =
        ∑ j : Fin G.collectedTerms.length, ∑ k ∈ Finset.range
            (i + armModeMoveAt (armCarrierMode F) (st * r) (armCarrierTerm G j).1),
          ((armCarrierTerm G j).2.1 : ℚ) * (armCarrierTerm G j).2.2 /
            ((k : ℚ) + (armCarrierTerm G j).1) ^ ((armCarrierTerm G j).2.1 + 1)
      simp only [hdiag]
      exact hQ fun s n => ∑ k ∈ Finset.range (i + armModeMoveAt (armCarrierMode F) (st * r) s),
        (n : ℚ) / ((k : ℚ) + s) ^ (n + 1)
    · rfl
    · rfl
  have h := (P.reweight w hw).positiveDecay
  rw [hD] at h
  exact h

#print axioms decay_of_reweight
end CatalanCore.Uniform.Decay.Machine.Lowner.Rows
