module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDMeasureBase
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDMeasureBase
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmMeasureNativeBase

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Finset Polynomial
open CatalanCore.Uniform CatalanCore.Uniform.Content.Generic.HOL
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Support

/-- A signed native content bound valid for every sequence of legal carrier members. -/
def ArmMeasureContent (D : TranslatedArmDesign) (vContent : ℝ) : Prop :=
  ∀ (mode : ℕ → TranslatedArmMode), (∀ k, mode k ∈ D.modes) →
  ∀ (deleted : ℕ → List ℕ), (∀ k, (deleted (armScale D k)).length ≤ D.depth) →
    (∀ k t, t ∈ deleted (armScale D k) → t < armScale D k) →
    (vContent : EReal) ≤ liminf (fun k : ℕ =>
      let n := armScale D k
      armMemberScore D (mode k) n (deleted n)) atTop

/-- The signed arm liminf is uniform in all declared modes and legal deleted lists. -/
theorem arm_member_score_eventually_of_content (D : TranslatedArmDesign) (hD : D.Covers)
    {vContent : ℝ} (content : ArmMeasureContent D vContent)
    {v ε : ℝ} (hv : v ≤ vContent) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ M ∈ D.modes, ∀ deleted : List ℕ,
      deleted.length ≤ D.depth → (∀ j ∈ deleted, j < armScale D k) →
      ((v - ε : ℝ) : EReal) < armMemberScore D M (armScale D k) deleted := by
  classical
  have hModes : ∃ M, M ∈ D.modes := by
    cases hm : D.modes with
    | nil => exact (hD.2.2.1 hm).elim
    | cons M rest => exact ⟨M, by simp⟩
  obtain ⟨M₀, hM₀⟩ := hModes
  let Legal (k : ℕ) := {x : TranslatedArmMode × List ℕ //
    x.1 ∈ D.modes ∧ x.2.length ≤ D.depth ∧ ∀ j ∈ x.2, j < armScale D k}
  let score (k : ℕ) (x : Legal k) := armMemberScore D x.val.1 (armScale D k) x.val.2
  let Bad (k : ℕ) := ∃ x : Legal k, score k x ≤ ((v - ε : ℝ) : EReal)
  let pick (k : ℕ) : Legal k :=
    if h : Bad k then Classical.choose h else ⟨(M₀, []), hM₀, by simp, by simp⟩
  let chooseDeleted (k : ℕ) : List ℕ := (pick k).val.2
  let del (n : ℕ) := chooseDeleted (n / D.stride - 1)
  have hIndex (k : ℕ) : armScale D k / D.stride - 1 = k := by
    simp only [armScale, Nat.mul_div_cancel_left _ hD.1, Nat.add_sub_cancel]
  have hDel (k : ℕ) : del (armScale D k) = (pick k).val.2 :=
    congrArg chooseDeleted (hIndex k)
  have hlim := content (fun k => (pick k).val.1)
    (fun k => (pick k).property.1) del
    (fun k => by rw [hDel]; exact (pick k).property.2.1)
    (fun k j hj => (pick k).property.2.2 j (by simpa only [hDel] using hj))
  have hl : (vContent : EReal) ≤ liminf (fun k : ℕ => score k (pick k)) atTop := by
    simpa only [score, hDel] using hlim
  have ht : ((v - ε : ℝ) : EReal) < (vContent : EReal) :=
    EReal.coe_lt_coe_iff.mpr ((sub_lt_self v hε).trans_le hv)
  filter_upwards [eventually_lt_of_lt_liminf (ht.trans_le hl)] with k hk
  intro M hM deleted hLen hNodes
  by_contra! hBad
  have hb : Bad k := ⟨⟨(M, deleted), hM, hLen, hNodes⟩, hBad⟩
  have hChosen : score k (pick k) ≤ ((v - ε : ℝ) : EReal) := by
    simpa only [pick, dite_eq_left hb] using Classical.choose_spec hb
  exact (not_lt_of_ge hChosen) hk

theorem arm_member_multiplier_eventually_of_content (D : TranslatedArmDesign) (hD : D.Covers)
    {vContent : ℝ} (content : ArmMeasureContent D vContent)
    {v ε : ℝ} (hv : v ≤ vContent) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ M ∈ D.modes, ∀ deleted : List ℕ,
      deleted.length ≤ D.depth → (∀ j ∈ deleted, j < armScale D k) →
      Real.log (armMemberMultiplier D M (armScale D k) deleted v : ℝ) ≤
        (-v + ε) * (armScale D k : ℝ) ^ 2 := by
  classical
  filter_upwards [arm_member_score_eventually_of_content D hD content hv hε] with k hk
  intro M hM deleted hLen hNodes
  by_cases hQ : armMemberPolynomial D M (armScale D k) deleted = 0
  · rw [armMemberMultiplier, ite_eq_left hQ]
    exact (armZeroMultiplier_log_le _ _).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hε]) (sq_nonneg _))
  have hh := hk M hM deleted hLen hNodes
  rw [arm_member_score_eq_neglog D M _ deleted v hQ, EReal.coe_lt_coe_iff] at hh
  have hn : 0 < (armScale D k : ℝ) := by
    exact_mod_cast Nat.mul_pos hD.1 (Nat.succ_pos k)
  have h := (lt_div_iff₀ (sq_pos_of_pos hn)).mp hh
  linarith only [h, show (-v + ε) * (armScale D k : ℝ) ^ 2 =
    -((v - ε) * (armScale D k : ℝ) ^ 2) by ring]

/-- Apply a native content provider, the pinned analytic decay, and N02 on
    the same positive Class D carrier and physical rank. -/
theorem classD_measure_of_content (D : TranslatedArmDesign) (F : ClassDDesign)
    (A : ClassDArmBinding D F) (hD : D.Covers) (hStep : F.LownerStep)
    {vContent v decay ρ μ : ℝ} (content : ArmMeasureContent D vContent) (hv : v ≤ vContent)
    (hDecay : HasScaledDecayD (classDPositiveFamily F) F.nativeScale 2 decay ρ)
    (hGap : 0 < decay + v) (hρ : 0 < ρ) (hμ : ρ / (decay + v) < μ) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-μ) < |F.centre - (p : ℝ) / q| := by
  classical
  let Fam := classDPositiveFamily F
  let c : Fam.ι → ℚ := fun i =>
    armMemberMultiplier D (A.mode i) (F.nativeScale i) (F.deleted i).toList v
  have hBetween : 1 / (decay + v) < μ / ρ := by
    apply (lt_div_iff₀ hρ).2
    simpa only [one_div, div_eq_mul_inv, mul_one, mul_comm] using hμ
  obtain ⟨a, ha, ha'⟩ := exists_between hBetween
  obtain ⟨b, hab, hb⟩ := exists_between ha'
  have hρb : ρ * b < μ := by
    simpa only [mul_comm] using (lt_div_iff₀ hρ).mp hb
  have hnv := classD_positive_nvWindow F hStep
    (μ := μ) ((one_div_pos.mpr hGap).trans ha) hab
  have hI (i : Fam.ι) (hi : Fam.Adm i) (j : ℕ) :
      ∃ z : ℤ, c i * (Fam.Q i).coeff j = z := by
    have hN : 0 < F.nativeScale i := Nat.mul_pos F.stride_pos hi.1
    obtain ⟨hLen, hNodes⟩ := classD_arm_deleted A i hi
    change ∃ z : ℤ, c i * (F.familyOf.Q i).coeff j = z
    rw [A.polynomial_eq i hi]
    exact arm_member_multiplier_integral D (A.mode i) (A.mode_mem i hi)
      (F.nativeScale i) hN (F.deleted i).toList hLen hNodes v j
  have hLog : ∀ ε > 0, ∃ R : ℕ, ∀ i : Fam.ι, Fam.Adm i → R ≤ F.nativeScale i →
      Real.log (c i : ℝ) ≤ (-v + ε) * (F.nativeScale i : ℝ) ^ 2 := by
    intro ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (arm_member_multiplier_eventually_of_content D hD content hv hε)
    refine ⟨armScale D K, fun i hi hr => ?_⟩
    have hRay := classD_arm_ray A i hi
    have hk : K ≤ i.1 - 1 := by
      apply Nat.le_of_not_gt
      intro hl
      have hlt : armScale D (i.1 - 1) < armScale D K :=
        Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hl) hD.1
      exact ((hRay ▸ hr).not_gt) hlt
    obtain ⟨hLen, hNodes⟩ := classD_arm_deleted A i hi
    simpa only [← hRay, c] using
      hK (i.1 - 1) hk (A.mode i) (A.mode_mem i hi) (F.deleted i).toList hLen
        (fun j hj => hRay ▸ hNodes j hj)
  obtain ⟨hc, hd, hn⟩ := rescaleContentFamily_m01 Fam F.nativeScale 2 c
    (Λ := -v) (fun _ _ => arm_member_multiplier_pos _ _ _ _ _)
    (fun i _ => SeqFamily.poly_natDegree (F.value i.1) (F.diagonal i.1) F.geometry i)
    hI hLog hDecay hnv
  refine measure_of_content_decay_nv (rescaleContentFamily Fam c) F.nativeScale 2
    (κ := 1) (K := 0) hc hd (by simpa only [sub_neg_eq_add] using hGap) hρ
    one_pos le_rfl (by decide) (by simp) ?_
    ⟨by simpa only [sub_neg_eq_add, sub_zero] using ha, hab⟩ hρb hn
  intro i _
  have h : ((Fam.deg i : ℕ) : ℝ) ≤ (F.nativeScale i : ℝ) := by
    exact_mod_cast classD_arm_degree A i
  simpa only [rescaleContentFamily, Nat.reduceSub, pow_one, one_mul, add_zero] using h

#print axioms arm_member_score_eventually_of_content
#print axioms arm_member_multiplier_eventually_of_content
#print axioms classD_measure_of_content

end CatalanCore.Uniform.Content.Generic.UR
