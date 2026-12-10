module
public import CatalanCore.Uniform.Content.Generic.UR.BetaType
public import CatalanCore.Uniform.Content.Generic.UR.BetaLawG
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaDilation
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaGaussPencil
public import CatalanCore.Uniform.Content.Machine.Assembly
public import CatalanCore.Uniform.Content.Machine.M01Bridge
public import CatalanCore.Uniform.Measure.ContentDecay
public import CatalanCore.GNV.GFamily
public import CatalanMeasure.Parametric.Degree
public import CatalanCore.Measure.TiedNV
import all CatalanCore.Uniform.Content.Machine.M01Bridge
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Content.Generic.UR
open Filter Finset GaussField
open CatalanCore.Uniform CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric
open CatalanCore.GNV
open scoped Polynomial Topology -- kernel-ok: proof-only polynomial notation, no evaluated formula

/-! ### The orders of `deltaPoly` -/

private theorem det_congr_fin {R : Type*} [CommRing R] {a b : ℕ} (h : a = b)
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R)
    (hAB : ∀ i j : Fin a, A i j = B (Fin.cast h i) (Fin.cast h j)) : A.det = B.det := by
  subst h
  congr 1
  ext i j
  simpa using hAB i j

/-- `deltaPoly` depends on `(P, N)` only through the five orders `P.x N`. -/
theorem deltaPoly_congr (P Q : Parameters) (N M : ℕ) (hn : P.n N = Q.n M) (hb : P.b N = Q.b M)
    (hq : P.q N = Q.q M) (hg : P.g N = Q.g M) (hh : P.h N = Q.h M) :
    deltaPoly P N = deltaPoly Q M := by
  have hC : P.C N = Q.C M := by simp only [Parameters.C, Parameters.L, hn, hb, hq]; rw [hg]
  have hH : P.H N = Q.H M := by simp only [Parameters.H, hC, hh]
  have hF : ∀ r k, filteredCatalanCoeffRat P N r k = filteredCatalanCoeffRat Q M r k := by
    intro r k
    simp only [filteredCatalanCoeffRat, rawCatalanCoeffRat, filterCoeffRat, rowP, rowDistance,
      rowOffset, hq, hb, hg, hh, hC, hH]
  have hE : ∀ r k, filteredEntryRat P 0 N r k = filteredEntryRat Q 0 M r k := by
    intro r k
    simp only [filteredEntryRat, rawEntryRat, filterCoeffRat, rowP, rowD, rowDistance,
      rowOffset, hq, hb, hg, hh, hC, hH]
  unfold deltaPoly
  refine det_congr_fin hn _ _ fun i j => ?_
  have := deltaPoly_matrix_entry P N i j
  have h2 := deltaPoly_matrix_entry Q M (Fin.cast hn i) (Fin.cast hn j)
  rw [this, h2]
  simp only [Fin.val_cast, hF, hE]

/-! ### The Beta family -/

/-- The base design: the orders of the Beta scheme at its dilation stride. -/
def betaBaseParams (S : BetaScheme) : Parameters := betaParametersAt S (betaDilationStride S)

/-- The Beta measure family: Catalan's determinant family at the base design and stride. -/
noncomputable def betaMeasureFamily (S : BetaScheme) : PolyFamily :=
  gFamily (betaBaseParams S) (betaDilationStride S)

theorem betaMeasureFamily_adm (S : BetaScheme) (M : ℕ) :
    (betaMeasureFamily S).Adm M ↔ 0 < M ∧ betaDilationStride S ∣ M := Iff.rfl

/-- The content side's polynomial at the physical scale `stride * m` is the family polynomial. -/
theorem betaParametersAt_deltaPoly (S : BetaScheme) (hS : S.Covers) (m : ℕ) :
    deltaPoly (betaParametersAt S (betaDilationStride S * m)) 1 =
      deltaPoly (betaBaseParams S) m := by
  have h1 := betaParametersAt_exact S _ hS (betaIntegralDilation_mul S m)
  have h0 := betaParametersAt_exact S _ hS (betaIntegralDilation_mul S 1)
  obtain ⟨hn, hb, hq, hg, hh⟩ := h1
  obtain ⟨hn0, hb0, hq0, hg0, hh0⟩ := h0
  rw [Nat.mul_one] at hn0 hb0 hq0 hg0 hh0
  have key : ∀ (x : ℚ) (a a0 : ℕ), (a : ℚ) = x * ((betaDilationStride S * m : ℕ) : ℚ) →
      (a0 : ℚ) = x * (betaDilationStride S : ℚ) → a = a0 * m := by
    intro x a a0 ha ha0
    have : (a : ℚ) = (a0 * m : ℕ) := by
      rw [ha]; push_cast; rw [ha0]; ring
    exact_mod_cast this
  apply deltaPoly_congr
  · simp only [Parameters.n, Nat.mul_one, betaBaseParams]
    exact key _ _ _ hn hn0
  · simp only [Parameters.b, Nat.mul_one, betaBaseParams]
    exact key _ _ _ hb hb0
  · simp only [Parameters.q, Nat.mul_one, betaBaseParams]
    exact key _ _ _ hq hq0
  · simp only [Parameters.g, Nat.mul_one, betaBaseParams]
    exact key _ _ _ hg hg0
  · simp only [Parameters.h, Nat.mul_one, betaBaseParams]
    exact key _ _ _ hh hh0

/-! ### The degree `n - g`, from `2 g < n` alone -/

private theorem keptRows_card' (P : Parameters) {N : ℕ} (hg : 2 * P.g N < P.n N) :
    (keptRows P N).card = P.n N - P.g N := by
  have hdrop : (Finset.univ.filter fun i : Fin (P.n N) => P.g N < i.val ∧ i.val ≤ 2 * P.g N).card =
      P.g N := by
    have h := Finset.card_bij (s := Finset.univ.filter fun i : Fin (P.n N) =>
        P.g N < i.val ∧ i.val ≤ 2 * P.g N) (t := Finset.Ioc (P.g N) (2 * P.g N))
      (fun i _ => i.val)
      (by intro a ha; simpa using ha)
      (by intro a _ b _ hab; exact Fin.ext hab)
      (by
        intro x hx
        simp only [Finset.mem_Ioc] at hx
        refine ⟨⟨x, by omega⟩, by simpa using hx, rfl⟩)
    rw [h, Nat.card_Ioc]
    omega
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (P.n N))))
    (fun i : Fin (P.n N) => P.g N < i.val ∧ i.val ≤ 2 * P.g N)
  rw [hdrop, Finset.card_univ, Fintype.card_fin] at hsum
  unfold keptRows
  omega

private theorem reflect_mul_catalan_row_eq_zero' (P : Parameters) {N : ℕ}
    (hg : 2 * P.g N < P.n N) (i : Fin (P.n N)) (hi : i ∉ keptRows P N) (k : Fin (P.n N)) :
    ((1 - reflectMatrix P N) * measureCatalanMatrix P N) i k = 0 := by
  simp only [keptRows, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
  have hj0 : 2 * P.g N - i.val < P.n N := by omega
  obtain ⟨j0, hj0v⟩ : ∃ j0 : Fin (P.n N), j0.val = 2 * P.g N - i.val := ⟨⟨_, hj0⟩, rfl⟩
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply,
    Finset.sum_eq_single j0]
  · simp only [reflectMatrix, measureCatalanMatrix, Matrix.of_apply]
    have hcond : j0.val < P.g N ∧ i.val = 2 * P.g N - j0.val := by omega
    rw [if_pos hcond, one_mul]
    have hr : j0.val ≤ 2 * P.g N := by omega
    rw [hcond.2, filteredCatalanCoeffRat_reflect P hr]
    ring
  · intro j _ hj
    simp only [reflectMatrix, Matrix.of_apply]
    have : ¬ (j.val < P.g N ∧ i.val = 2 * P.g N - j.val) := by
      intro h
      apply hj
      ext
      omega
    rw [if_neg this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `natDegree (deltaPoly P N) ≤ n - g`, using only `2 g < n` (the proof of
`natDegree_deltaPoly_le_ng` never uses the positivity of `b, q, h`). -/
theorem natDegree_deltaPoly_le_ng_of_lt (P : Parameters) {N : ℕ} (hg : 2 * P.g N < P.n N) :
    (deltaPoly P N).natDegree ≤ P.n N - P.g N := by
  set E := 1 - reflectMatrix P N with hE
  have hdetE : Matrix.det (E.map Polynomial.C) = (1 : ℚ[X]) := by
    have h := RingHom.map_det (Polynomial.C : ℚ →+* ℚ[X]) E
    rw [RingHom.mapMatrix_apply] at h
    rw [← h, hE, det_one_sub_reflectMatrix, map_one]
  have hM : E.map Polynomial.C * ((Polynomial.X : ℚ[X]) • (measureCatalanMatrix P N).map Polynomial.C +
      (measureBaseMatrix P N).map Polynomial.C) =
      (Polynomial.X : ℚ[X]) • (E * measureCatalanMatrix P N).map Polynomial.C +
        (E * measureBaseMatrix P N).map Polynomial.C := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.map_mul, Matrix.map_mul]
  have hdelta : deltaPoly P N =
      Matrix.det ((Polynomial.X : ℚ[X]) • (E * measureCatalanMatrix P N).map Polynomial.C +
        (E * measureBaseMatrix P N).map Polynomial.C) := by
    rw [← hM, Matrix.det_mul, hdetE, one_mul]
    rfl
  rw [hdelta, ← keptRows_card' P hg]
  exact OAI.InternalCatalan.natDegree_det_X_smul_add_le_of_rows _ _ _
    (fun i hi k => reflect_mul_catalan_row_eq_zero' P hg i hi k)

/-! ### Orders of the base design -/

/-- The degree slope of the family: `n - g` per unit of the physical scale. -/
noncomputable def betaDegreeSlope (S : BetaScheme) : ℝ := ((S.n - S.g : ℚ) : ℝ)

private theorem betaBase_cast (S : BetaScheme) (hS : S.Covers) :
    ((betaBaseParams S).n0 : ℚ) = S.n * betaDilationStride S ∧
    ((betaBaseParams S).g0 : ℚ) = S.g * betaDilationStride S := by
  have h := betaParametersAt_exact S _ hS (betaIntegralDilation_mul S 1)
  rw [Nat.mul_one] at h
  exact ⟨h.1, h.2.2.2.1⟩

/-- On the admitted members `s * m`, `m > 0`, the degree gap `2 g < n` holds. -/
private theorem betaBase_gap (S : BetaScheme) (hS : betaGuard S) {m : ℕ} (hm : 0 < m) :
    2 * (betaBaseParams S).g m < (betaBaseParams S).n m := by
  obtain ⟨hcov, -, hg⟩ := hS
  obtain ⟨hn, hgg⟩ := betaBase_cast S hcov
  have hs : (0 : ℚ) < betaDilationStride S := by exact_mod_cast betaDilationStride_pos S
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have h : (2 * ((betaBaseParams S).g0 : ℚ)) < (betaBaseParams S).n0 := by
    rw [hn, hgg]; nlinarith
  have h' : 2 * (betaBaseParams S).g0 < (betaBaseParams S).n0 := by exact_mod_cast h
  simp only [Parameters.g, Parameters.n]
  nlinarith

theorem betaMeasureFamily_deg_real (S : BetaScheme) (hS : betaGuard S) (M : ℕ)
    (hM : (betaMeasureFamily S).Adm M) :
    (((betaMeasureFamily S).deg M : ℕ) : ℝ) ≤ betaDegreeSlope S * (M : ℝ) ^ 1 + 0 := by
  obtain ⟨hM0, m, rfl⟩ := hM
  have hs := betaDilationStride_pos S
  have hm : 0 < m := Nat.pos_of_mul_pos_left hM0
  have hgap := betaBase_gap S hS hm
  obtain ⟨hn, hgg⟩ := betaBase_cast S hS.1
  have hdiv : betaDilationStride S * m / betaDilationStride S = m := Nat.mul_div_cancel_left m hs
  have hle : (betaBaseParams S).g m ≤ (betaBaseParams S).n m := by omega
  change (((betaBaseParams S).n (betaDilationStride S * m / betaDilationStride S) -
    (betaBaseParams S).g (betaDilationStride S * m / betaDilationStride S) : ℕ) : ℝ) ≤ _
  rw [hdiv, Nat.cast_sub hle]
  have hq : (((betaBaseParams S).n m : ℕ) : ℚ) - (((betaBaseParams S).g m : ℕ) : ℚ) =
      (S.n - S.g) * ((betaDilationStride S * m : ℕ) : ℚ) := by
    simp only [Parameters.n, Parameters.g, Nat.cast_mul, hn, hgg]
    push_cast
    ring
  have hr : (((betaBaseParams S).n m : ℕ) : ℝ) - (((betaBaseParams S).g m : ℕ) : ℝ) =
      (((S.n - S.g : ℚ) : ℝ)) * ((betaDilationStride S * m : ℕ) : ℝ) := by
    exact_mod_cast hq
  rw [hr, betaDegreeSlope, pow_one, add_zero]

/-! ### The coefficient score -/

/-- The Gauss valuation of the formal pencil is at most the valuation of every nonzero coefficient. -/
theorem gaussVal_eval₂_le (p : ℕ) [Fact p.Prime] (Q : ℚ[X]) (j : ℕ) (hj : Q.coeff j ≠ 0) :
    gaussVal p Unit (Q.eval₂ (betaGaussRat p) (betaGaussX p)) ≤
      (padicValRat p (Q.coeff j) : WithTop ℤ) := by
  classical
  let f : MvPolynomial Unit ℚ_[p] := ∑ i ∈ Finset.range (Q.natDegree + 1),
    MvPolynomial.C ((Q.coeff i : ℚ) : ℚ_[p]) * MvPolynomial.X () ^ i
  have hmap : Q.eval₂ (betaGaussRat p) (betaGaussX p) =
      algebraMap (MvPolynomial Unit ℚ_[p]) (GaussK p Unit) f := by
    rw [Polynomial.eval₂_eq_sum_range]
    simp only [f, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
  have hgv : gaussVal p Unit (algebraMap (MvPolynomial Unit ℚ_[p]) (GaussK p Unit) f) = gv f :=
    Valuation.extendToLocalization_apply_map_apply (gaussValA p Unit)
      (gaussValA_supp p Unit) (GaussK p Unit) f
  have hjd : j ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero hj
  have hc : f.coeff (Finsupp.single () j) = ((Q.coeff j : ℚ) : ℚ_[p]) := by
    simp only [f, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have : Finsupp.single () i ≠ Finsupp.single () j := fun h => hij (by simpa using h)
      simp [this]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjd)) h
  rw [hmap, hgv]
  refine (gv_le_coeff f (Finsupp.single () j)).trans ?_
  rw [hc, Padic.addValuation.apply (by exact_mod_cast hj), Padic.valuation_ratCast]

/-- **The coefficient score of the Beta family.** At every admitted member, the Beta content
valuation is below the valuation of every nonzero coefficient of the family polynomial. -/
theorem betaMeasureFamily_score (S : BetaScheme) (hS : betaGuard S) (M : ℕ)
    (hM : (betaMeasureFamily S).Adm M) (p : ℕ) (hp : p.Prime) (j : ℕ)
    (hj : ((betaMeasureFamily S).Q M).coeff j ≠ 0) :
    betaLawValuation S M p ≤ (padicValRat p (((betaMeasureFamily S).Q M).coeff j) : WithTop ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hcov, hmat, -⟩ := hS
  obtain ⟨hM0, m, rfl⟩ := hM
  have hs := betaDilationStride_pos S
  have hok : S.ScaleOK (betaDilationStride S * m) :=
    (betaScaleOK_iff S _).mpr (betaIntegralDilation_mul S m)
  have hQ : (betaMeasureFamily S).Q (betaDilationStride S * m) = deltaPoly (betaBaseParams S) m := by
    simp only [betaMeasureFamily, gFamily, Nat.mul_div_cancel_left m hs]
  rw [hQ] at hj ⊢
  rw [betaLawValuation_eq_gauss S _ p hcov hmat hok, betaRawGaussMatrix_det,
    betaParametersAt_deltaPoly S hcov m]
  exact gaussVal_eval₂_le p _ j hj


/-! ### The measure theorem -/

/-- The nonvanishing hypothesis of the Beta measure theorem, at the effective gap `D`:
a nonvanishing window `[a log q, b log q]` for every window with `a` above `κ / D`, `ρ b < μ`. -/
def BetaNV (S : BetaScheme) (D ρ μ : ℝ) : Prop :=
  ∀ a b : ℝ, betaDegreeSlope S / D < a → a < b → ρ * b < μ →
    NVWindow (betaMeasureFamily S) id μ a b

theorem betaDegreeSlope_pos (S : BetaScheme) (hS : betaGuard S) : 0 < betaDegreeSlope S := by
  obtain ⟨hcov, -, hg⟩ := hS
  have h : (0 : ℚ) < S.n - S.g := by
    have := hcov.2.2.2.1
    linarith
  unfold betaDegreeSlope
  exact_mod_cast h

/-- **The Beta measure theorem.** -/
theorem beta_design_measure (S : BetaScheme) (hS : betaGuard S) {e : ClosedExpr}
    (he : classIntegrateC (betaType.conductor S) (betaType.template S.compile)
      (betaType.window S) = some e)
    {decay ρ μ : ℝ}
    (hDecay : HasScaledDecayD (betaMeasureFamily S) id 2 decay ρ)
    (hGap : 0 < decay + (betaType.rootValue S e).eval)
    (hρ : 0 < ρ)
    (hμ : ρ * (betaDegreeSlope S / (decay + (betaType.rootValue S e).eval)) < μ)
    (hNV : BetaNV S (decay + (betaType.rootValue S e).eval) ρ μ) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-μ) < |OAI.InternalCatalan.catalan - (p : ℝ) / q| := by
  classical
  let v := (betaType.rootValue S e).eval
  have hκ : 0 < betaDegreeSlope S := betaDegreeSlope_pos S hS
  let Fam := betaMeasureFamily S
  let s := betaDilationStride S
  have hs : 0 < s := betaDilationStride_pos S
  let X : ℝ := ((betaWindow S : ℚ) : ℝ)
  have hX : 0 < X := by
    dsimp only [X]
    exact_mod_cast betaType.window_pos S
  have hContent : (v : EReal) ≤ liminf (fun k : ℕ =>
      masterIntContent (betaLawValuation S (s * (k + 1)))
        (primeWindow X⁻¹ (s * (k + 1))) 0 (s * (k + 1))) atTop := by
    dsimp only [v, X]
    rw [ConstructionType.rootValue_eval]
    exact betaType.root_contentC S hS he
  let c : Fam.ι → ℚ := fun M =>
    memberMultiplier (betaLawValuation S) X M v (Fam.Q M)
  have hScore (M : Fam.ι) (hM : Fam.Adm M) (p : ℕ) (hp : p.Prime) (j : ℕ)
      (hj : (Fam.Q M).coeff j ≠ 0) :
      betaLawValuation S M p ≤ (padicValRat p ((Fam.Q M).coeff j) : WithTop ℤ) :=
    betaMeasureFamily_score S hS M hM p hp j hj
  have hBetween : betaDegreeSlope S / (decay + v) < μ / ρ := by
    apply (lt_div_iff₀ hρ).2
    linarith [mul_comm ρ (betaDegreeSlope S / (decay + v))]
  obtain ⟨a, ha, ha'⟩ := exists_between hBetween
  obtain ⟨b, hab, hb⟩ := exists_between ha'
  have hρb : ρ * b < μ := by
    simpa only [mul_comm] using (lt_div_iff₀ hρ).mp hb
  have hnv := hNV a b ha hab hρb
  have hI (M : Fam.ι) (hM : Fam.Adm M) (j : ℕ) :
      ∃ z : ℤ, c M * (Fam.Q M).coeff j = z := by
    apply memberMultiplier_integral (betaLawValuation S) hX _ _ _ j
      (fun p hp hj => hScore M hM p hp j hj)
    intro p hp hout
    obtain ⟨hM0, m, rfl⟩ := hM
    have hm : 0 < m := Nat.pos_of_mul_pos_left hM0
    have hRay : s * (m - 1 + 1) = s * m := by congr 1; omega
    have hsc : betaLawG.scale S (m - 1) = s * m := by rw [betaLawG_scale]; exact hRay
    have := betaType.exterior S hS (m - 1) p hp
    rw [hsc] at this
    exact this hout
  have hLog : ∀ ε > 0, ∃ R : ℕ, ∀ M : Fam.ι, Fam.Adm M → R ≤ id M →
      Real.log (c M : ℝ) ≤ (-v + ε) * ((id M : ℕ) : ℝ) ^ 2 := by
    intro ε hε
    have hlt : ((v - ε : ℝ) : EReal) < (v : EReal) :=
      EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (eventually_lt_of_lt_liminf (hlt.trans_le hContent))
    refine ⟨s * (K + 1), fun M hM hr => ?_⟩
    obtain ⟨hM0, m, rfl⟩ := hM
    have hm : 0 < m := Nat.pos_of_mul_pos_left hM0
    have hKm : K + 1 ≤ m := Nat.le_of_mul_le_mul_left hr hs
    have hRay : s * (m - 1 + 1) = s * m := by congr 1; omega
    have hLower := hK (m - 1) (by omega)
    rw [hRay] at hLower
    by_cases hQ : Fam.Q (s * m) = 0
    · change Real.log (memberMultiplier (betaLawValuation S) X
        (s * m) v (Fam.Q (s * m)) : ℝ) ≤ _
      rw [memberMultiplier, if_pos hQ]
      exact (zeroMultiplier_log_le _ _).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (sq_nonneg _))
    have hCoeff : ∃ j, (Fam.Q (s * m)).coeff j ≠ 0 := by
      by_contra! hz
      exact hQ (Polynomial.ext fun j => (hz j).trans (Polynomial.coeff_zero j).symm)
    obtain ⟨j, hj⟩ := hCoeff
    have hAdm : Fam.Adm (s * m) := ⟨hM0, m, rfl⟩
    have hFinite (p : ℕ) (hp : p ∈ primeWindow X⁻¹ (s * m)) :
        betaLawValuation S (s * m) p ≠ ⊤ := by
      intro hTop
      have hs' := hScore _ hAdm p (window_prime hX _ _ hp) j hj
      rw [hTop] at hs'
      exact WithTop.not_top_le_coe _ hs'
    have hUpper := content_upper (betaLawValuation S (s * m))
      (primeWindow X⁻¹ (s * m)) (s * m)
      (window_prime hX _) hFinite
    have hBound := EReal.coe_le_coe_iff.mp (hLower.le.trans hUpper)
    have hN : 0 < s * m := hM0
    have hPow : 0 < ((s * m : ℕ) : ℝ) ^ 2 := pow_pos (by exact_mod_cast hN) 2
    have hCross := (le_div_iff₀ hPow).mp hBound
    change Real.log (memberMultiplier (betaLawValuation S) X
      (s * m) v (Fam.Q (s * m)) : ℝ) ≤ _
    rw [memberMultiplier, if_neg hQ]
    change _ ≤ (-v + ε) * ((s * m : ℕ) : ℝ) ^ 2
    nlinarith only [hCross]
  have hdegree (M : Fam.ι) (hM : Fam.Adm M) : (Fam.Q M).natDegree ≤ Fam.deg M := by
    obtain ⟨hM0, m, rfl⟩ := hM
    have hm : 0 < m := Nat.pos_of_mul_pos_left hM0
    change (deltaPoly (betaBaseParams S) (s * m / s)).natDegree ≤
      (betaBaseParams S).n (s * m / s) - (betaBaseParams S).g (s * m / s)
    rw [Nat.mul_div_cancel_left m hs]
    exact natDegree_deltaPoly_le_ng_of_lt _ (betaBase_gap S hS hm)
  obtain ⟨hc, hd, hn⟩ := rescaleContentFamily_m01 Fam id 2 c
    (Λ := -v) (fun M _ => memberMultiplier_pos (betaLawValuation S) hX _ _ _)
    hdegree hI hLog hDecay hnv
  refine measure_of_content_decay_nv (rescaleContentFamily Fam c) id 2
    (κ := betaDegreeSlope S) (K := 0) hc hd (by simpa only [sub_neg_eq_add] using hGap) hρ hκ le_rfl
    (by decide) (by simp) ?_
    ⟨by simpa only [sub_neg_eq_add, sub_zero] using ha, hab⟩ hρb hn
  intro M hM
  exact betaMeasureFamily_deg_real S hS M hM

#print axioms beta_design_measure

/-- The named-centre form: the centre of the family is Catalan's constant itself, so a rational
multiple `catalan = c * x` gives the plain measure of `x`, using `plain_measure_smul`. The
nonvanishing hypothesis is needed at the exponents below `μ`. -/
theorem beta_design_measure_at_named_centre (S : BetaScheme) (hS : betaGuard S) {e : ClosedExpr}
    (he : classIntegrateC (betaType.conductor S) (betaType.template S.compile)
      (betaType.window S) = some e)
    {decay ρ μ x : ℝ} {c : ℚ}
    (hDecay : HasScaledDecayD (betaMeasureFamily S) id 2 decay ρ)
    (hc : c ≠ 0)
    (hCentre : OAI.InternalCatalan.catalan = (c : ℝ) * x)
    (hGap : 0 < decay + (betaType.rootValue S e).eval)
    (hρ : 0 < ρ)
    (hμ : ρ * (betaDegreeSlope S / (decay + (betaType.rootValue S e).eval)) < μ)
    (hNV : ∀ μ' : ℝ, μ' < μ → BetaNV S (decay + (betaType.rootValue S e).eval) ρ μ') :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-μ) < |x - (p : ℝ) / q| := by
  obtain ⟨μ', hμ', hμ''⟩ := exists_between hμ
  have h := beta_design_measure S hS he hDecay hGap hρ hμ' (hNV μ' hμ'')
  rw [hCentre] at h
  exact CatalanCore.Measure.plain_measure_smul hc hμ'' h

#print axioms beta_design_measure_at_named_centre

/-! ### The G239 design -/

/-- The G239 Beta design: matched, `(n, b, q, g, h) = (58, 35/4, 3, 21/4, 15/4)`, raw basis. -/
def betaG239 : BetaScheme := ⟨1 / 2, 58, 35 / 4, 3, 21 / 4, 15 / 4, 2, -3 / 2, .raw⟩

theorem betaG239_guard : betaGuard betaG239 := by
  unfold betaGuard BetaScheme.Covers betaMatched
  norm_num [betaG239]

theorem betaG239_stride : betaDilationStride betaG239 = 4 := by
  unfold betaDilationStride betaShapePositions
  decide +kernel

theorem betaG239_base : betaBaseParams betaG239 = g239 := by
  unfold betaBaseParams
  rw [betaG239_stride]
  decide +kernel

/-- The Beta family at G239 is the native G239 family. -/
theorem beta_g239_family_eq : betaMeasureFamily betaG239 = g239Family := by
  unfold betaMeasureFamily
  rw [betaG239_base, betaG239_stride]

theorem betaG239_slope : betaDegreeSlope betaG239 = 211 / 4 := by
  unfold betaDegreeSlope betaG239
  norm_num

#print axioms beta_g239_family_eq
#print axioms betaG239_guard
end CatalanCore.Uniform.Content.Generic.UR
