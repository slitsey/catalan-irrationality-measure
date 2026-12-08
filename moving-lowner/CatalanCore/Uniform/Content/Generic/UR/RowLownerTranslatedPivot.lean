module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedBorder
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedPencil
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherGExprC15Assignment
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCharge

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL Finset
open Copied
open scoped Matrix

/-- A bordered pivot transports a displacement through the same row and column
projections as it transports the pencil. The label operators may differ on the
four sides, so the identity also applies when the pivot owns alternating labels. -/
theorem translatedLownerSchur_displacement {K P I J G : Type*} [Ring K]
    [Fintype P] [Fintype I] [Fintype J] [Fintype G] [DecidableEq P]
    (A E R₀ C₀ : Matrix P P K) (B : Matrix P J K) (C : Matrix I P K)
    (D : Matrix I J K) (R₁ : Matrix I I K) (C₁ : Matrix J J K)
    (U₀ : Matrix P G K) (U₁ : Matrix I G K) (V₀ : Matrix G P K)
    (V₁ : Matrix G J K) (W : Matrix G G K)
    (hEA : E * A = 1) (hAE : A * E = 1)
    (hA : A * C₀ - R₀ * A = U₀ * W * V₀)
    (hB : B * C₁ - R₀ * B = U₀ * W * V₁)
    (hC : C * C₀ - R₁ * C = U₁ * W * V₀)
    (hD : D * C₁ - R₁ * D = U₁ * W * V₁) :
    (D - C * E * B) * C₁ - R₁ * (D - C * E * B) =
      (U₁ - C * E * U₀) * W * (V₁ - V₀ * E * B) := by
  have inverseDisplacement : C₀ * E - E * R₀ = E * (U₀ * W * V₀) * E := by
    rw [← hA, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · rw [← Matrix.mul_assoc E A C₀, hEA, Matrix.one_mul]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, hAE, Matrix.mul_one]
  have productDisplacement :
      (C * E * B) * C₁ - R₁ * (C * E * B) =
        C * E * (B * C₁ - R₀ * B) + (C * C₀ - R₁ * C) * E * B -
          C * (C₀ * E - E * R₀) * B := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  calc
    _ = (D * C₁ - R₁ * D) - ((C * E * B) * C₁ - R₁ * (C * E * B)) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    _ = _ := by
      rw [productDisplacement, hD, hB, hC, inverseDisplacement]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel



/-- The two-term inverse of a pivot after reduction modulo the square
of the uniformizer. -/
theorem translatedLownerPivotInverse_first {k P : Type*} [CommRing k]
    [Fintype P] [DecidableEq P] (t : k) (ht : t * t = 0)
    (A₀ A₁ E : Matrix P P k) (hEA : E * A₀ = 1) (hAE : A₀ * E = 1) :
    let B := A₀ + t • A₁
    let F := E - t • (E * A₁ * E)
    B * F = 1 ∧ F * B = 1 := by
  have hleft : A₀ * (E * A₁ * E) = A₁ * E := by
    rw [← Matrix.mul_assoc A₀ (E * A₁) E, ← Matrix.mul_assoc A₀ E A₁, hAE, Matrix.one_mul]
  have hright : E * A₁ * E * A₀ = E * A₁ := by
    rw [Matrix.mul_assoc (E * A₁) E A₀, hEA, Matrix.mul_one]
  dsimp only
  constructor
  · simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ht, zero_smul, smul_add, smul_sub, hAE, hleft, add_zero, sub_zero, sub_add_cancel] <;> abel
  · simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ht, zero_smul, smul_add, smul_sub, hEA, hright, add_zero, sub_zero, sub_add_cancel]

/-- The exact two projected coefficients of a residual row in the square
quotient. Transposition provides the column formula. -/
theorem translatedLownerPivotProjection_first {k P I T : Type*} [CommRing k]
    [Fintype P] [Fintype I] [Fintype T] (t : k) (ht : t * t = 0)
    (E A₁ : Matrix P P k) (C₀ C₁ : Matrix I P k)
    (L₀ L₁ : Matrix P T k) (G₀ G₁ : Matrix I T k) :
    (G₀ + t • G₁) - (C₀ + t • C₁) * (E - t • (E * A₁ * E)) * (L₀ + t • L₁) =
      (G₀ - C₀ * E * L₀) + t •
        (G₁ - C₁ * E * L₀ - C₀ * (E * L₁ - E * A₁ * E * L₀)) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, ht, zero_smul, smul_add, smul_sub, Matrix.mul_assoc, zero_add, add_zero,
    sub_zero, Matrix.zero_mul, Matrix.mul_zero]
  abel



private theorem translatedLownerSumInvResidues {p : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (w : ZMod p) : ∑ a : ZMod p, (a - w)⁻¹ = 0 := by
  let reflect : Equiv.Perm (ZMod p) :=
    ⟨fun a => w + (w - a), fun a => w + (w - a),
      fun a => by ring, fun a => by ring⟩
  let s := ∑ a : ZMod p, (a - w)⁻¹
  have hneg : s = -s := by
    calc
      s = ∑ a : ZMod p, (reflect a - w)⁻¹ :=
        (Equiv.sum_comp reflect (fun a => (a - w)⁻¹)).symm
      _ = -s := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro a _
        change (w + (w - a) - w)⁻¹ = -((a - w)⁻¹)
        rw [show w + (w - a) - w = -(a - w) by ring, inv_neg]
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    omega
  have hz : (2 : ZMod p) * s = 0 := by
    rw [two_mul]
    exact (congrArg (fun a => a + s) hneg).trans (neg_add_cancel s)
  exact (mul_eq_zero.mp hz).resolve_left htwo

/-- The two leading orientations are transposes. The common part of their
off-residue sum cancels, leaving a scalar multiple of the skew two-by-two matrix. -/
theorem translatedLownerOffResidue_scalar {p : ℕ} [Fact p.Prime]
    {k : Type*} [Field k] [CharP k p] (hp : 3 ≤ p)
    (w : ZMod p) (orientation : ZMod p → Bool) (U : Matrix (Fin 2) (Fin 2) k) :
    let z := ZMod.castHom (dvd_refl p) k
    ∃ a : k, (∑ r : ZMod p, ((z r - z w)⁻¹ : k) •
      (if orientation r then U.transpose else U)) = !![0, a; -a, 0] := by
  let z := ZMod.castHom (dvd_refl p) k
  let c (r : ZMod p) : k := (z r - z w)⁻¹
  have hc : ∑ r : ZMod p, c r = 0 := by
    have hz := congrArg z (translatedLownerSumInvResidues hp w)
    simpa only [c, map_sum, map_inv₀, map_sub, map_zero] using hz
  let d (r : ZMod p) : k := if orientation r then c r else 0
  have hentry (r : ZMod p) (i j : Fin 2) :
      c r * (if orientation r then U.transpose else U) i j =
        c r * U i j + d r * (U j i - U i j) := by
    cases h : orientation r <;> simp [h, d, Matrix.transpose_apply] <;> ring
  change ∃ a : k, (∑ r : ZMod p, c r •
      (if orientation r then U.transpose else U)) = !![0, a; -a, 0]
  refine ⟨(∑ r : ZMod p, d r) * (U 1 0 - U 0 1), ?_⟩
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hentry]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hc, zero_mul, zero_add]
  fin_cases i <;> fin_cases j <;> simp <;> ring


/-- Adding multiples of the leading projections to the first projections
preserves the mixed wedge whenever the leading wedge vanishes. -/
theorem translatedLownerMixedWedge_scale {k : Type*} [CommRing k]
    (u₀ u₁ v₀ v₁ : k × k) (a b : k)
    (h : u₀.1 * v₀.2 - u₀.2 * v₀.1 = 0) :
    u₀.1 * (v₁.2 + b * v₀.2) - u₀.2 * (v₁.1 + b * v₀.1) +
      ((u₁.1 + a * u₀.1) * v₀.2 - (u₁.2 + a * u₀.2) * v₀.1) =
      u₀.1 * v₁.2 - u₀.2 * v₁.1 + (u₁.1 * v₀.2 - u₁.2 * v₀.1) := by
  linear_combination (a + b) * h



private theorem pivot_labels_nodup (Q : TranslatedLownerPivot) (p : ℕ) (b : Bool) :
    (Q.labels p b).Nodup := by
  unfold TranslatedLownerPivot.labels
  dsimp only
  refine List.nodup_append.mpr ⟨List.nodup_range.map (fun _ _ h => by omega),
    (List.nodup_range.map (fun _ _ h => by omega)).filter _, ?_⟩
  intro a ha c hc h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
  have hi' := List.mem_range.mp hi
  omega

private theorem residual_label_mem {xs ys pr pc : List ℕ} {i : ℕ × Bool}
    (hi : i ∈ translatedLownerResidual xs pr pc ys) : i.1 ∈ xs ∨ i.1 ∈ pc := by
  unfold translatedLownerResidual at hi
  rcases List.mem_append.mp hi with h | h
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    exact Or.inl (List.mem_filter.mp hw).1
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    exact Or.inr (List.mem_filter.mp hw).1

private theorem residual_ordinary_mem {xs ys pr pc : List ℕ} {i : ℕ × Bool}
    (hi : i ∈ translatedLownerResidual xs pr pc ys) (h : i.2 = false) : i.1 ∈ xs := by
  unfold translatedLownerResidual at hi
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
    exact (List.mem_filter.mp hw).1
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    exact (by decide : true ≠ false) h |>.elim

private theorem fin_range_map_getD {α : Type*} {n : ℕ} (f : Fin n → α)
    (d : α) (i : Fin n) : ((List.finRange n).map f).getD i.val d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt)]
  simp

theorem translatedLownerSumPotentials (xs : List ℕ) (n : ℕ) (hn : xs.length = n) :
    (∑ i : Fin n, (xs.getD i.val 0 : ℤ)) = (xs.sum : ℤ) := by
  subst n
  rw [← List.sum_ofFn]
  simp_rw [List.getD_eq_getElem _ _ (Fin.isLt _)]
  rw [List.ofFn_getElem_eq_map]
  exact (Nat.cast_list_sum (R := ℤ) xs).symm

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K]
  {v : AddValuation K (WithTop ℤ)} {p : ℕ}

private theorem shiftScale_probe {h a : ℕ} (hp : p.Prime) (ha : a ≤ h) (x : K) :
    (p : K) ^ h * (x / (p : K) ^ (h - a)) = (p : K) ^ a * x := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  nth_rw 1 [← Nat.add_sub_of_le ha, pow_add]
  field_simp [hp0]

private theorem scale_compare {n : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (x : K) (b : ℕ) (hx : TranslatedLownerGaussProbe v p x)
    (A : Matrix (Fin n) (Fin n) (Polynomial ℚ)) :
    let f (y : K) := Polynomial.eval₂RingHom (algebraMap ℚ K) y
    v ((f (x / (p : K) ^ b)).mapMatrix A).det ≤ v ((f x).mapMatrix A).det := by
  dsimp only
  rw [← RingHom.map_det, ← RingHom.map_det]
  simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval_map] using hx.2 A.det b

/-- The actual native matrix is affine in its probe. Its polynomial matrix has
constant term the native rational matrix at zero and linear term the double-node
indicator. The deletion list is identical at every probe specialization. -/
noncomputable def armNativePivotPencil (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ) :
    let F := armNativeFrame D M n deleted (0 : ℚ)
    Matrix (Fin F.n) (Fin F.n) (Polynomial ℚ) :=
  let F := armNativeFrame D M n deleted (0 : ℚ)
  Matrix.of fun i j => Polynomial.C (F.lowner i j) +
    if F.xs i = F.ys j then Polynomial.X else 0

set_option Elab.async false in
theorem armNativePivotPencil_eval (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ) (y : K) :
    (Polynomial.eval₂RingHom (algebraMap ℚ K) y).mapMatrix
      (armNativePivotPencil D M n deleted) = (armNativeFrame D M n deleted y).lowner := by
  let dataQ : RatData ℚ := RatData.ofTerms (armModeTermsAt D M n)
  let dataK : RatData K := RatData.ofTerms (armModeTermsAt D M n)
  have hf (t : ℕ) : (dataQ.f t : K) = dataK.f t := by
    simp [dataQ, dataK, RatData.f, RatData.r, RatData.ofTerms, Rat.cast_sum, Rat.cast_list_sum,
      List.map_map, Function.comp_def]
  have hd (t : ℕ) : (dataQ.dsum t : K) = dataK.dsum t := by
    simp [dataQ, dataK, RatData.dsum, RatData.dr, RatData.ofTerms, Rat.cast_sum, Rat.cast_list_sum,
      List.map_map, Function.comp_def]
  let F₀ := armNativeFrame D M n deleted (0 : ℚ)
  let F := armNativeFrame D M n deleted y
  ext i j
  change (Polynomial.eval₂RingHom (algebraMap ℚ K) y)
    (Polynomial.C (F₀.lowner i j) + (if F₀.xs i = F₀.ys j then Polynomial.X else 0)) =
      F.lowner i j
  by_cases h : F₀.xs i = F₀.ys j
  · have h' : F.xs i = F.ys j := h
    rw [if_pos h, CauchyFrame.lowner_apply_diag F₀ i j h,
      CauchyFrame.lowner_apply_diag F i j h']
    change (Polynomial.eval₂RingHom (algebraMap ℚ K) y)
      (Polynomial.C (RatData.diag dataQ (0 - armModeOffsetAt D M n) 0
        (fun _ => 1) (F₀.xs i).toNat) + Polynomial.X) =
      RatData.diag dataK (y - (armModeOffsetAt D M n : K)) 0
        (fun _ => 1) (F₀.xs i).toNat
    simp [RatData.diag, hd]
    ring
  · have h' : F.xs i ≠ F.ys j := h
    rw [if_neg h, add_zero, CauchyFrame.lowner_apply_ne F₀ i j h,
      CauchyFrame.lowner_apply_ne F i j h']
    change (Polynomial.eval₂RingHom (algebraMap ℚ K) y) (Polynomial.C
      ((((F₀.ys j - F₀.xs i : ℤ) : ℚ))⁻¹ *
        (dataQ.f (F₀.ys j).toNat - dataQ.f (F₀.xs i).toNat))) =
        (((F₀.ys j - F₀.xs i : ℤ) : K))⁻¹ *
        (dataK.f (F₀.ys j).toNat - dataK.f (F₀.xs i).toNat)
    simp [hf]

theorem armNativePivotProbe_compare (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (hp : p.Prime) (hpv : PAdicVal v p) (x : K) (b : ℕ)
    (hx : TranslatedLownerGaussProbe v p x) :
    v (armNativeFrame D M n deleted (x / (p : K) ^ b)).lowner.det ≤
      v (armNativeFrame D M n deleted x).lowner.det := by
  calc
    _ = v ((Polynomial.eval₂RingHom (algebraMap ℚ K) (x / (p : K) ^ b)).mapMatrix
        (armNativePivotPencil D M n deleted)).det :=
      congrArg (fun (A : Matrix (Fin (armNativeFrame D M n deleted x).n)
          (Fin (armNativeFrame D M n deleted x).n) K) => v A.det)
        (armNativePivotPencil_eval D M n deleted (x / (p : K) ^ b)).symm
    _ ≤ v ((Polynomial.eval₂RingHom (algebraMap ℚ K) x).mapMatrix
        (armNativePivotPencil D M n deleted)).det :=
      scale_compare hp hpv x b hx (armNativePivotPencil D M n deleted)
    _ = _ := congrArg (fun (A : Matrix (Fin (armNativeFrame D M n deleted x).n)
        (Fin (armNativeFrame D M n deleted x).n) K) => v A.det)
      (armNativePivotPencil_eval D M n deleted x)



#print axioms translatedLownerSchur_displacement
#print axioms translatedLownerPivotProjection_first
#print axioms translatedLownerOffResidue_scalar
#print axioms translatedLownerMixedWedge_scale
#print axioms armNativePivotProbe_compare

end

end CatalanCore.Uniform.Content.Generic.UR
