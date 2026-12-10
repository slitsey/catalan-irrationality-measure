module

public import CatalanCore.Uniform.Decay.Machine.Eval.RayHandoff
public import CatalanCore.Uniform.Decay.Machine.Eval.TailWire

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# The glued root of a ray: tube root on `[0, T₁]`, then the chart branch of the inverted curve

For `T > T₁` the root of the ray leg is `y(T) = v · w^{-κ}`, `w = 1/T`, `v` the chart branch of the inverted
curve at the chord parameter `r = 1 - T₁/T ∈ (0, 1)` of the tail leg `restrictTo u₁ 1`. All four requirements of a
lift (`P = 0`, `P_y ≠ 0`, `lead ≠ 0`, `den F'' ≠ 0`) transfer from the inverted curve by the substitution
identities of `CurveSubst`.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology

/-- the leading coefficient of the inverted curve -/
theorem CurvePoly.substRay_lead {n : ℕ} (P : CurvePoly n) (a d : ClosedFormComplexExpr n) (κ : ℤ)
    (x : Fin n → ℝ) {w : ℂ} (hw : w ≠ 0) :
    cpolyAt (P.substRay a d κ).lead x w =
      w ^ (P.substRayDegree a d κ : ℤ) * w ^ (-(κ * (P.deg : ℤ))) *
        cpolyAt P.lead x (cpt x a + cpt x d * w⁻¹) := by
  have h := cpolyAt_inf_coeff ((P.translate a).scaleZ d) κ x w hw (Fin.last P.deg)
  have e1 : cpolyAt (((P.translate a).scaleZ d).coeff (Fin.last P.deg)) x w⁻¹ =
      cpolyAt P.lead x (cpt x a + cpt x d * w⁻¹) := by
    show cpolyAt (ClosedFormComplexPolynomial.subst
      (ClosedFormComplexPolynomial.mul (ClosedFormComplexPolynomial.ofExpr d) ClosedFormComplexPolynomial.zVar)
      (ClosedFormComplexPolynomial.subst
        (ClosedFormComplexPolynomial.add ClosedFormComplexPolynomial.zVar
          (ClosedFormComplexPolynomial.ofExpr a)) (P.coeff (Fin.last P.deg)))) x w⁻¹ = _
    rw [cpolyAt_subst, cpolyAt_mul, cpolyAt_ofExpr, cpolyAt_zVar, cpolyAt_subst, cpolyAt_add, cpolyAt_zVar,
      cpolyAt_ofExpr]
    show cpolyAt (P.coeff (Fin.last P.deg)) x _ = cpolyAt (P.coeff (Fin.last P.deg)) x _
    congr 1
    ring
  show cpolyAt ((((P.translate a).scaleZ d).inf κ).coeff (Fin.last P.deg)) x w = _
  rw [h, e1, Fin.val_last]
  rfl

/-- the denominator of the inverted differential coefficient -/
theorem CurveFun.substRay_den_eval {n : ℕ} (R : CurveFun n) (a d : ClosedFormComplexExpr n) (κ : ℤ)
    (x : Fin n → ℝ) {w v : ℂ} (hw : w ≠ 0) :
    (R.substRay a d κ).den.eval x w v = w ^ (R.num.substRayDegree a d κ + 2) *
      (w ^ (R.den.substRayDegree a d κ) * R.den.eval x (cpt x a + cpt x d * w⁻¹) (v * w ^ (-κ))) := by
  unfold CurveFun.substRay
  simp only [CurvePoly.eval_smul, cpolyAt_pow, cpolyAt_zVar, CurvePoly.substRay_eval _ _ _ _ x hw]

/-- The glued root of a ray leg: the tube root `y` on `[0, T₁]` and, beyond `T₁`, the chart branch of the
inverted curve transported back (`y(T) = v w^{-κ}`). -/
theorem glued_root_ray {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (hray : l.shape = LegShape.ray) (tail tailI : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (hh : rayHand S (b.toBalls S) ch.κ tail = some tailI)
    (htd : TailData S ch (LegSpec.rayChord (1 / tail.t₀)) (b.toBalls S) tailI zr tauS)
    (hv : ch.valid S st (f.rayInverted l.start l.finish ch.κ) (b.toBalls S) cert tailI zr tauS = true)
    (htube : krawczykDisc S (f.rayInverted l.start l.finish ch.κ).poly (b.toBalls S)
      ((LegSpec.rayChord (n := n) (1 / tail.t₀)).pieceBall S (b.toBalls S) tailI.t₀ tailI.t₁) tailI.disc = true)
    {y : ℝ → ℂ} (hyc : ContinuousOn y (Set.Icc (0 : ℝ) tail.t₁))
    (hsheet : ∀ t ∈ Set.Icc (0 : ℝ) tail.t₁, ((l.at x).point t, y t) ∈ f.poly.sheets x)
    (hdisc : tail.disc.Contains S (y tail.t₁))
    (hden : ∀ t ∈ Set.Icc (0 : ℝ) tail.t₁, f.secondDerivative.den.eval x ((l.at x).point t) (y t) ≠ 0) :
    ∃ yg : ℝ → ℂ, (∀ t ∈ Set.Icc (0 : ℝ) tail.t₁, yg t = y t) ∧ ContinuousOn yg (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), f.poly.eval x ((l.at x).point t) (yg t) = 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), (f.poly.pder .y).eval x ((l.at x).point t) (yg t) ≠ 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), cpolyAt f.poly.lead x ((l.at x).point t) ≠ 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), f.secondDerivative.den.eval x ((l.at x).point t) (yg t) ≠ 0) := by
  classical
  have hxs := CertifiedParameters.toBalls_contains hS hx
  obtain ⟨h0q, h01q, hI0, hI1⟩ := rayHand_spec hh
  have ht1q : 0 < tail.t₁ := lt_trans h0q h01q
  have h0r : (0 : ℝ) < tail.t₀ := by exact_mod_cast h0q
  have ht1r : (0 : ℝ) < tail.t₁ := by exact_mod_cast ht1q
  have hltr : (tail.t₀ : ℝ) < tail.t₁ := by exact_mod_cast h01q
  have hw₀ : (0 : ℚ) < 1 / tail.t₀ := one_div_pos.2 h0q
  have hu0 : (0 : ℝ) < 1 - ((tail.t₀ / tail.t₁ : ℚ) : ℝ) := by
    have : (tail.t₀ / tail.t₁ : ℚ) < 1 := (div_lt_one ht1q).2 h01q
    have : ((tail.t₀ / tail.t₁ : ℚ) : ℝ) < 1 := by exact_mod_cast this
    linarith
  have hu1 : (0 : ℝ) < ((tail.t₀ / tail.t₁ : ℚ) : ℝ) := by exact_mod_cast div_pos h0q ht1q
  have ht01I : (tailI.t₀ : ℝ) < tailI.t₁ := by
    rw [hI0, hI1]; push_cast at hu0 ⊢; linarith
  have ht1I : (tailI.t₁ : ℝ) < 1 := by
    rw [hI1]; push_cast at hu1 ⊢; linarith
  obtain ⟨s', hadm, hglue⟩ := tail_liftAdmissible_glue (f.rayInverted l.start l.finish ch.κ) hS st b cert hx
    (LegSpec.rayChord (1 / tail.t₀)) tailI zr tauS ch htd hv ht01I ht1I htube
  -- notation
  set te : ℝ := (tail.t₁ : ℝ) with hte
  have hte0 : 0 < te := ht1r
  have hu1' : (tailI.t₁ : ℝ) = 1 - (tail.t₀ : ℝ) / te := by
    rw [hI1, hte]; push_cast; try ring
  have hat : (tail.t₀ : ℝ) / te < 1 := (div_lt_one hte0).2 hltr
  have hinvW1 : invW (1 / tail.t₀) (tailI.t₁ : ℝ) = 1 / te := by
    unfold invW
    rw [hu1']
    push_cast
    field_simp
    ring
  have hinvWT : ∀ T : ℝ, te < T →
      invW (1 / tail.t₀) ((tailI.t₁ : ℝ) + (1 - te / T) * (1 - (tailI.t₁ : ℝ))) = 1 / T := by
    intro T hT
    have hT0 : T ≠ 0 := (lt_trans hte0 hT).ne'
    unfold invW
    rw [hu1']
    push_cast
    field_simp
    ring
  have hrT : ∀ T : ℝ, te < T → (1 - te / T) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro T hT
    have hT0 : 0 < T := lt_trans hte0 hT
    refine ⟨?_, ?_⟩
    · have : te / T < 1 := (div_lt_one hT0).2 hT
      linarith
    · have : 0 < te / T := div_pos hte0 hT0
      linarith
  have hpt : ∀ T : ℝ, te < T →
      (((LegSpec.rayChord (n := n) (1 / tail.t₀)).at x).restrictTo (tailI.t₁ : ℝ) 1).point (1 - te / T) =
        ((1 / T : ℝ) : ℂ) := by
    intro T hT
    rw [restrictTo_point, rayChord_point, hinvWT T hT]
  have hpt0 : (((LegSpec.rayChord (n := n) (1 / tail.t₀)).at x).restrictTo (tailI.t₁ : ℝ) 1).point 0 =
      ((1 / te : ℝ) : ℂ) := by
    rw [restrictTo_point, rayChord_point, zero_mul, add_zero, hinvW1]
  let c : ℝ → ℂ := fun T => s'.y (1 - te / T) * ((1 / T : ℝ) : ℂ) ^ (-ch.κ)
  let yg : ℝ → ℂ := fun T => if T ≤ te then y T else c T
  have hyg_le : ∀ T, T ≤ te → yg T = y T := fun T hT => by simp [yg, hT]
  have hyg_gt : ∀ T, te < T → yg T = c T := fun T hT => by simp [yg, not_le.2 hT]
  have hw1 : ((1 / te : ℝ) : ℂ) ≠ 0 := by
    have : (1 / te : ℝ) ≠ 0 := (one_div_pos.2 hte0).ne'
    exact_mod_cast this
  -- the junction
  have hroot_te : f.poly.eval x ((l.at x).point te) (y te) = 0 := (hsheet te ⟨hte0.le, le_rfl⟩).2
  have hy1 : tailI.disc.Contains S (y te * ((1 / te : ℝ) : ℂ) ^ ch.κ) := by
    have := rayHand_contains hS hxs hh (u := (tailI.t₁ : ℝ)) (by rw [hu1']; linarith [hat])
      le_rfl hdisc
    rwa [hinvW1] at this
  have hlimS : Tendsto s'.y (nhdsWithin 0 (Set.Ioi 0)) (nhds (y te * ((1 / te : ℝ) : ℂ) ^ ch.κ)) := by
    refine hglue _ hy1 ?_
    rw [hpt0]
    show (f.rayInverted l.start l.finish ch.κ).poly.eval x ((1 / te : ℝ) : ℂ) _ = 0
    show (f.poly.substRay l.start l.finish ch.κ).eval x ((1 / te : ℝ) : ℂ) _ = 0
    rw [CurvePoly.substRay_branch _ _ _ _ x hw1]
    have hinv : ((1 / te : ℝ) : ℂ)⁻¹ = (te : ℂ) := by push_cast; simp
    rw [hinv, mul_assoc, ← zpow_add₀ hw1, add_neg_cancel, zpow_zero, mul_one]
    rw [← LegSpec.at_point_ray l x hray te]
    exact hroot_te
  have hmap : Tendsto (fun T : ℝ => 1 - te / T) (nhdsWithin te (Set.Ioi te)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun T : ℝ => 1 - te / T) te :=
        continuousAt_const.sub (continuousAt_const.div continuousAt_id hte0.ne')
      have h0 : (1 - te / te : ℝ) = 0 := by simp [hte0.ne']
      have := hc.tendsto
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with T hT
      exact (hrT T hT).1
  have hwcont : ContinuousAt (fun T : ℝ => ((1 / T : ℝ) : ℂ) ^ (-ch.κ)) te := by
    have : ContinuousAt (fun T : ℝ => ((1 / T : ℝ) : ℂ)) te := by
      refine Complex.continuous_ofReal.continuousAt.comp ?_
      exact continuousAt_const.div continuousAt_id hte0.ne'
    exact this.zpow₀ _ (Or.inl hw1)
  have hlimc : Tendsto c (nhdsWithin te (Set.Ioi te)) (nhds (y te)) := by
    have h1 := hlimS.comp hmap
    have h2 := hwcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi te))
    have h3 := h1.mul h2
    have e : y te * ((1 / te : ℝ) : ℂ) ^ ch.κ * ((1 / te : ℝ) : ℂ) ^ (-ch.κ) = y te := by
      rw [mul_assoc, ← zpow_add₀ hw1, add_neg_cancel, zpow_zero, mul_one]
    rw [e] at h3
    exact h3
  have hc_cont : ContinuousOn c (Set.Ioi te) := by
    have h1 : ContinuousOn s'.y (Set.Ioo 0 1) := by
      have := hadm.1
      exact this
    have hr : ContinuousOn (fun T : ℝ => 1 - te / T) (Set.Ioi te) := by
      intro T hT
      have hT0 : T ≠ 0 := (lt_trans hte0 hT).ne'
      exact (continuousAt_const.sub (continuousAt_const.div continuousAt_id hT0)).continuousWithinAt
    have h2 := h1.comp hr (fun T hT => hrT T hT)
    have h3 : ContinuousOn (fun T : ℝ => ((1 / T : ℝ) : ℂ) ^ (-ch.κ)) (Set.Ioi te) := by
      intro T hT
      have hT0 : T ≠ 0 := (lt_trans hte0 hT).ne'
      have hw : ((1 / T : ℝ) : ℂ) ≠ 0 := by
        have : (1 / T : ℝ) ≠ 0 := (one_div_ne_zero hT0)
        exact_mod_cast this
      have : ContinuousAt (fun T : ℝ => ((1 / T : ℝ) : ℂ)) T := by
        refine Complex.continuous_ofReal.continuousAt.comp ?_
        exact continuousAt_const.div continuousAt_id hT0
      exact (this.zpow₀ _ (Or.inl hw)).continuousWithinAt
    exact h2.mul h3
  have hyc' : ContinuousOn y (Set.Icc 0 te) := hyc
  have key := glue_continuousOn (y := y) (c := c) (te := te) isOpen_Ioi (fun T hT => hT) hyc' hc_cont hlimc
  have hunion : Set.Icc (0 : ℝ) te ∪ Set.Ioi te = Set.Ici 0 := Set.Icc_union_Ioi_eq_Ici hte0.le
  rw [hunion] at key
  -- the properties beyond `te`
  have hgt : ∀ T : ℝ, te < T →
      f.poly.eval x ((l.at x).point T) (yg T) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point T) (yg T) ≠ 0 ∧ cpolyAt f.poly.lead x ((l.at x).point T) ≠ 0 ∧
      f.secondDerivative.den.eval x ((l.at x).point T) (yg T) ≠ 0 := by
    intro T hT
    have hT0 : T ≠ 0 := (lt_trans hte0 hT).ne'
    have hint : (1 - te / T) ∈ (((LegSpec.rayChord (n := n) (1 / tail.t₀)).at x).restrictTo (tailI.t₁ : ℝ) 1).interior :=
      hrT T hT
    obtain ⟨a1, a2, a3, a4⟩ := hadm.2.1 (1 - te / T) hint
    rw [hpt T hT] at a1 a2 a3 a4
    have hw : ((1 / T : ℝ) : ℂ) ≠ 0 := by
      have : (1 / T : ℝ) ≠ 0 := one_div_ne_zero hT0
      exact_mod_cast this
    have hinv : ((1 / T : ℝ) : ℂ)⁻¹ = (T : ℂ) := by push_cast; simp
    have hptT : (l.at x).point T = cpt x l.start + cpt x l.finish * (T : ℂ) :=
      LegSpec.at_point_ray l x hray T
    have hcT : c T = s'.y (1 - te / T) * ((1 / T : ℝ) : ℂ) ^ (-ch.κ) := rfl
    rw [hyg_gt T hT, hcT, hptT]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := (CurvePoly.substRay_branch f.poly l.start l.finish ch.κ x hw).1 a1
      rwa [hinv] at this
    · intro h0
      apply a2
      show ((f.poly.substRay l.start l.finish ch.κ).pder .y).eval x ((1 / T : ℝ) : ℂ) (s'.y (1 - te / T)) = 0
      rw [CurvePoly.substRay_pder_y _ _ _ _ x hw, hinv, h0, mul_zero]
    · intro h0
      apply a3
      show cpolyAt (f.poly.substRay l.start l.finish ch.κ).lead x ((1 / T : ℝ) : ℂ) = 0
      rw [CurvePoly.substRay_lead _ _ _ _ x hw, hinv, h0, mul_zero]
    · intro h0
      apply a4
      show (f.secondDerivative.substRay l.start l.finish ch.κ).den.eval x ((1 / T : ℝ) : ℂ) (s'.y (1 - te / T)) = 0
      rw [CurveFun.substRay_den_eval _ _ _ _ x hw, hinv, h0, mul_zero, mul_zero]
  have hle : ∀ T : ℝ, 0 ≤ T → T ≤ te →
      f.poly.eval x ((l.at x).point T) (yg T) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point T) (yg T) ≠ 0 ∧ cpolyAt f.poly.lead x ((l.at x).point T) ≠ 0 ∧
      f.secondDerivative.den.eval x ((l.at x).point T) (yg T) ≠ 0 := by
    intro T h0 hT
    have htI : T ∈ Set.Icc (0 : ℝ) tail.t₁ := ⟨h0, hT⟩
    have hs := hsheet T htI
    have hsep := (f.poly.mem_base_iff x _).1 hs.1
    rw [hyg_le T hT]
    exact ⟨hs.2, f.poly.pder_ne_zero_of_sheet x hsep.2 hs.2, hsep.1, hden T htI⟩
  refine ⟨yg, fun t ht => hyg_le t ht.2, key, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_or_gt t te with h | h
    · exact (hle t ht h).1
    · exact (hgt t h).1
  · rcases le_or_gt t te with h | h
    · exact (hle t ht h).2.1
    · exact (hgt t h).2.1
  · rcases le_or_gt t te with h | h
    · exact (hle t ht h).2.2.1
    · exact (hgt t h).2.2.1
  · rcases le_or_gt t te with h | h
    · exact (hle t ht h).2.2.2
    · exact (hgt t h).2.2.2

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.glued_root_ray
#print axioms CatalanCore.Uniform.Decay.Machine.CurvePoly.substRay_lead
#print axioms CatalanCore.Uniform.Decay.Machine.CurveFun.substRay_den_eval
