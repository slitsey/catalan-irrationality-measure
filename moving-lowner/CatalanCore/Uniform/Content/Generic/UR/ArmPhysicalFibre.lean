module

public import CatalanCore.Uniform.Content.Generic.UR.ArmFibreCandidate
public import CatalanCore.Uniform.Content.Generic.UR.LownerFormulaBlock
public import CatalanCore.Uniform.Content.Generic.UR.LownerFibreCopied
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaFirstForm

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Copied

open Finset Matrix HOL

/-! Physical reindexing and first-block reduction for an arbitrary translated
arm depth. The period-membership and prime digit inputs are local to one fibre. -/


private theorem armPeriod_ediv {p σ : ℕ} (hp : 0 < p) (hσ : σ < p) (j : ℕ) :
    (((σ + p * j : ℕ) : ℤ) / (p : ℤ) : ℤ) = (j : ℤ) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hσ' : (σ : ℤ) < p := by exact_mod_cast hσ
  rw [Nat.cast_add, Nat.cast_mul, Int.add_mul_ediv_left _ _ hp'.ne',
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hσ', zero_add]

private theorem armPeriod_emod {p σ : ℕ} (hσ : σ < p) (j : ℕ) :
    ((σ + p * j : ℕ) : ℤ) % (p : ℤ) = (σ : ℤ) := by
  rw [← Int.natCast_mod]
  simp [Nat.add_mod, Nat.mod_eq_of_lt hσ]

theorem armPhysicalFibreIndex {n p N : ℕ} (hp : 0 < p) (σ : Fin p)
    (xs : Fin n → ℤ) (hinj : Function.Injective xs) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j < N)
    (hspan : ∀ t ∈ Finset.univ.image xs, 0 ≤ t ∧ t < ((N * p : ℕ) : ℤ))
    (hread : ∀ j < N, ((σ.val + p * j : ℕ) : ℤ) ∈ Finset.univ.image xs ↔ j ∈ J) :
    ∃ e : J ≃ {i : Fin n // lownerLambdaLabel hp (xs i) = σ},
      ∀ j, xs (e j).val = ((σ.val + p * j.val : ℕ) : ℤ) := by
  classical
  let f (j : ℕ) := ((σ.val + p * j : ℕ) : ℤ)
  have hA : (Finset.univ.image xs).filter (fun t => t % (p : ℤ) = (σ.val : ℤ)) =
      J.image f := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨i, -, rfl⟩,hmod⟩
      have hi : xs i ∈ Finset.univ.image xs := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨ht₀, ht₁⟩ := hspan (xs i) hi
      let k := (xs i).toNat
      have hkZ : (k : ℤ) = xs i := Int.toNat_of_nonneg ht₀
      rw [← hkZ, ← Int.natCast_mod] at hmod
      have hmod' : k % p = σ.val := Int.ofNat_injective hmod
      have hdecomp : σ.val + p * (k / p) = k := by
        simpa only [hmod'] using Nat.mod_add_div k p
      have hlt : k < N * p := by
        rw [← hkZ] at ht₁
        exact_mod_cast ht₁
      have hj : k / p < N := (Nat.div_lt_iff_lt_mul hp).mpr hlt
      have hf : f (k / p) = xs i := by
        change ((σ.val + p * (k / p) : ℕ) : ℤ) = xs i
        rw [hdecomp,hkZ]
      have hm : f (k / p) ∈ Finset.univ.image xs := by rwa [hf]
      exact ⟨k / p, (hread _ hj).mp hm, hf⟩
    · rintro ⟨j,hj,rfl⟩
      refine ⟨Finset.mem_image.mp ((hread _ (hJ _ hj)).mpr hj), ?_⟩
      exact armPeriod_emod σ.isLt j
  let e := lownerLambda_fibre_index xs hinj hp σ.isLt J hA
  exact ⟨e.val.trans (lownerLambda_label_fibre_equiv hp xs σ).symm, e.property⟩

section FiniteFirstForm

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)} {p d : ℕ}

local notation "k" => IsLocalRing.ResidueField R
local notation "P" => algebraMap R K ϖ

/-- Read a normalized first block at two actual labels in the same
translated residue, using their physical period indices. -/
private theorem armFirstFormAt
    (hp : p.Prime) (hpv : PAdicVal v p) (hϖ : Irreducible ϖ)
    (hP : v P = 1) (hcast : (P : K) = (p : K))
    (hvR : ∀ z : R, 0 ≤ v (algebraMap R K z))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (hB : F.BulkRange p) (hκ : F.PolarDepth v P d)
    (hA : ∀ i j, 0 ≤ v (F.normA P d i j)) (i j : Fin F.n)
    (σ : Fin p) (i' j' : ℕ) (hi : F.xs i = ((σ.val + p * i' : ℕ) : ℤ))
    (hj : F.ys j = ((σ.val + p * j' : ℕ) : ℤ))
    (V E : ℤ → ℚ)
    (hVr : lownerResidue hR (P ^ d * F.f (F.xs i)) (hκ.1 _ (F.xs_mem_nodes i)) =
      lownerQDigit k (V (F.xs i)))
    (hVc : lownerResidue hR (P ^ d * F.f (F.ys j)) (hκ.1 _ (F.ys_mem_nodes j)) =
      lownerQDigit k (V (F.ys j)))
    (hE : ∀ ht : F.xs i ∈ F.R ∩ F.C, lownerResidue hR (P ^ (d + 1) * F.d (F.xs i))
      (hκ.2 _ ht) = lownerQDigit k (E (F.xs i)))
    (hVi : ¬ p ∣ (V (F.xs i)).den) (hVj : ¬ p ∣ (V (F.ys j)).den)
    (hsub : ¬ p ∣ (V (F.ys j) - V (F.xs i)).den)
    (hdiv : ¬ p ∣ ((V (F.ys j) - V (F.xs i)) / ((j' : ℚ) - i')).den) :
    lownerFirstDigit hR F d hA i j = lownerQDigit k (if i' = j' then E (F.xs i)
      else (V (F.ys j) - V (F.xs i)) / ((j' : ℚ) - i')) := by
  classical
  have hσ : F.xs i % (p : ℤ) = F.ys j % (p : ℤ) := by
    rw [hi,hj,armPeriod_emod σ.isLt,armPeriod_emod σ.isLt]
  have hperiod : ((F.ys j / (p : ℤ) - F.xs i / (p : ℤ) : ℤ) : ℚ) = (j' : ℚ) - i' := by
    rw [hi,hj,armPeriod_ediv hp.pos σ.isLt,armPeriod_ediv hp.pos σ.isLt]
    push_cast
    rfl
  have hdiag : F.xs i = F.ys j ↔ i' = j' := by
    rw [hi,hj]
    constructor
    · intro h
      exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel (Int.ofNat_injective h))
    · intro h
      rw [h]
  have hqr := lownerLambda_first_form_fibre_at hp hpv hϖ hP hcast hvR hR F hB hκ hA
    i j hσ V E hVr hVc hE hVi hVj hsub (fun h => lownerPeriod_not_dvd F hB i j h hσ)
    (by rwa [hperiod])
  rw [hperiod] at hqr
  refine hqr.trans (congrArg (lownerQDigit k) ?_)
  exact if_congr hdiag rfl rfl

end FiniteFirstForm

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)} {p d : ℕ}

local notation "k" => IsLocalRing.ResidueField R
local notation "P" => algebraMap R K ϖ

/-- Exact physical representatives and the two leading digits give the rational
first block used by the finite candidate theorem. -/
theorem armPhysical_fibre_read
    (hp : p.Prime) (hpv : PAdicVal v p) (hϖ : Irreducible ϖ)
    (hP : v P = 1) (hcast : (P : K) = (p : K))
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ x : K, 0 ≤ v x → ∃ a : R, algebraMap R K a = x)
    (F : CauchyFrame K) (hB : F.BulkRange p) (hκ : F.PolarDepth v P d)
    (hA : ∀ i j, 0 ≤ v (F.normA P d i j)) (hd : 0 < d)
    (σ : Fin p) (A : ArmFibreClass) (digits : ℕ → LownerDigit)
    (hLevel : ∀ j, A.level j = (digits j).value)
    (hBlock : ∀ i j, A.block i j = lownerBlockEntry digits i.val j.val)
    (hEarly : ∀ j, A.beforePole j → j = 0)
    (V : ℤ → ℚ)
    (hV : ∀ t (ht : t ∈ F.nodes),
      lownerResidue hR (P ^ d * F.f t) (hκ.1 t ht) = lownerQDigit k (V t))
    (hDigit : ∀ j ∈ A.rows ∪ A.columns, ∀ t : ℤ, t = ((σ.val + p * j : ℕ) : ℤ) →
      (t ∈ F.nodes → 1 ≤ v (P ^ d * F.f t - ((digits j).value : K))) ∧
      (t ∈ F.R ∩ F.C → 1 ≤ v (P ^ (d + 1) * F.d t - ((digits j).derivative : K))) ∧
      (A.beforePole j → t ∈ F.R ∩ F.C → 0 ≤ v (F.d t)))
    (hDen : ∀ j ∈ A.rows ∪ A.columns,
      ¬ p ∣ (digits j).value.den ∧ ¬ p ∣ (digits j).derivative.den)
    (hDiv : ∀ i ∈ A.rows, ∀ j ∈ A.columns,
      ¬ p ∣ ((digits j).value - (digits i).value).den ∧
      ¬ p ∣ (((digits j).value - (digits i).value) / ((j : ℚ) - i)).den)
    (hSecond : A.paired = true → ∀ i ∈ A.rows ∪ A.columns, ∀ t : ℤ, t = ((σ.val + p * i : ℕ) : ℤ) →
      (2 : WithTop ℤ) ≤ v (P ^ (d + 1) * F.d t - ((digits i).derivative : K)) ∧
      ∀ j ∈ A.rows ∪ A.columns, ∀ u : ℤ, u = ((σ.val + p * j : ℕ) : ℤ) →
        (2 : WithTop ℤ) ≤ v (P ^ d * F.f u - P ^ d * F.f t -
          (((digits j).value - (digits i).value : ℚ) : K))) :
    let row := fun i : Fin F.n => lownerLambdaLabel hp.pos (F.xs i)
    let col := fun j : Fin F.n => lownerLambdaLabel hp.pos (F.ys j)
    let T := (lownerIntegralMatrix hR (F.normA P d) hA).submatrix
      (fun i : {i : Fin F.n // row i = σ} => i.val) (fun j : {j : Fin F.n // col j = σ} => j.val)
    ∀ (er : A.rows ≃ {i : Fin F.n // row i = σ}) (ec : A.columns ≃ {j : Fin F.n // col j = σ}),
      (∀ i, F.xs (er i).val = ((σ.val + p * i.val : ℕ) : ℤ)) →
      (∀ j, F.ys (ec j).val = ((σ.val + p * j.val : ℕ) : ℤ)) →
      Nonempty (ArmPhysicalFibreRead v T
        (fun i => lownerQDigit k (V (F.xs i.val)))
        (fun j => lownerQDigit k (V (F.ys j.val))) A) := by
  classical
  dsimp only
  intro er ec hr hc
  have hV₀ (j : ℕ) (hj : j ∈ A.rows ∪ A.columns) (t : ℤ) (ht : t ∈ F.nodes)
      (he : t = ((σ.val + p * j : ℕ) : ℤ)) :
      lownerResidue hR (P ^ d * F.f t) (hκ.1 t ht) = lownerQDigit k (digits j).value := by
    have hq := lownerRatIntegral hpv (digits j).value (hDen j hj).1
    exact (lownerResidue_eq_of_sub hR hvR (hκ.1 t ht) hq ((hDigit j hj t he).1 ht)).trans
      (lownerRatDigit hR hpv hϖ hP hvR _ (hDen j hj).1)
  have hE₀ (j : ℕ) (hj : j ∈ A.rows ∪ A.columns) (t : ℤ) (ht : t ∈ F.R ∩ F.C)
      (he : t = ((σ.val + p * j : ℕ) : ℤ)) :
      lownerResidue hR (P ^ (d + 1) * F.d t) (hκ.2 t ht) = lownerQDigit k (digits j).derivative := by
    have hq := lownerRatIntegral hpv (digits j).derivative (hDen j hj).2
    exact (lownerResidue_eq_of_sub hR hvR (hκ.2 t ht) hq ((hDigit j hj t he).2.1 ht)).trans
      (lownerRatDigit hR hpv hϖ hP hvR _ (hDen j hj).2)
  have hRow (i : A.rows) : i.val ∈ A.rows ∪ A.columns := mem_union_left _ i.property
  have hCol (j : A.columns) : j.val ∈ A.rows ∪ A.columns := mem_union_right _ j.property
  refine ⟨⟨er, ec, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i j
    let a := (er i).val
    let b := (ec j).val
    let Vr (t : ℤ) := (digits (t.toNat / p)).value
    let Er (t : ℤ) := (digits (t.toNat / p)).derivative
    have hap : (F.xs a).toNat / p = i.val := by
      rw [hr i, Int.toNat_natCast, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt σ.isLt, zero_add]
    have hbp : (F.ys b).toNat / p = j.val := by
      rw [hc j, Int.toNat_natCast, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt σ.isLt, zero_add]
    have hVra : Vr (F.xs a) = (digits i.val).value := by simp [Vr, hap]
    have hVrb : Vr (F.ys b) = (digits j.val).value := by simp [Vr, hbp]
    have hEra : Er (F.xs a) = (digits i.val).derivative := by simp [Er, hap]
    have h := armFirstFormAt hp hpv hϖ hP hcast hvR hR F hB hκ hA a b σ
      i.val j.val (hr i) (hc j) Vr Er
      (by rw [hVra]; exact hV₀ i.val (hRow i) _ (F.xs_mem_nodes a) (hr i))
      (by rw [hVrb]; exact hV₀ j.val (hCol j) _ (F.ys_mem_nodes b) (hc j))
      (fun ht => by rw [hEra]; exact hE₀ i.val (hRow i) _ ht (hr i))
      (by rw [hVra]; exact (hDen i.val (hRow i)).1)
      (by rw [hVrb]; exact (hDen j.val (hCol j)).1)
      (by rw [hVra, hVrb]; exact (hDiv i.val i.property j.val j.property).1)
      (by rw [hVra, hVrb]; exact (hDiv i.val i.property j.val j.property).2)
    rw [hVra, hVrb, hEra] at h
    change lownerFirstDigit hR F d hA a b = lownerQDigit k (A.block i j)
    simpa only [hBlock, lownerBlockEntry] using h
  · intro i
    rw [hLevel]
    let ht := F.xs_mem_nodes (er i).val
    exact (hV _ ht).symm.trans (hV₀ i.val (hRow i) _ ht (hr i))
  · intro j
    rw [hLevel]
    let ht := F.ys_mem_nodes (ec j).val
    exact (hV _ ht).symm.trans (hV₀ j.val (hCol j) _ ht (hc j))
  · intro i j hi hj
    have hpq : i.val = j.val := (hEarly _ hi).trans (hEarly _ hj).symm
    have he : F.xs (er i).val = F.ys (ec j).val := by rw [hr i, hc j, hpq]
    have hr' : F.xs (er i).val ∈ F.R := mem_image_of_mem _ (mem_univ _)
    have hc' : F.xs (er i).val ∈ F.C := by
      rw [he]
      exact mem_image_of_mem _ (mem_univ _)
    have hIntegral := (hDigit i.val (hRow i) _ (hr i)).2.2 hi (mem_inter.mpr ⟨hr', hc'⟩)
    have hEntry : (2 : WithTop ℤ) ≤ v (F.normA P d (er i).val (ec j).val) := by
      rw [F.normA_apply, F.lowner_apply_diag (er i).val (ec j).val he,
        AddValuation.map_mul, AddValuation.map_pow, hP, nsmul_one]
      exact (show (2 : WithTop ℤ) ≤ ((d + 1 : ℕ) : WithTop ℤ) by
        exact_mod_cast Nat.succ_le_succ hd).trans (le_add_of_nonneg_right hIntegral)
    change 2 ≤ v (((lownerIntegralMatrix hR (F.normA P d) hA).map (algebraMap R K))
      (er i).val (ec j).val)
    rw [lownerIntegralMatrix_map]
    exact hEntry
  · intro hPaired i j
    let a := (er i).val
    let b := (ec j).val
    change 2 ≤ v (((lownerIntegralMatrix hR (F.normA P d) hA).map (algebraMap R K)) a b - _)
    rw [lownerIntegralMatrix_map, hBlock]
    obtain ⟨hDiag, hOff⟩ := hSecond hPaired i.val (hRow i) _ (hr i)
    unfold lownerBlockEntry
    by_cases hij : i.val = j.val
    · have he : F.xs a = F.ys b := by rw [hr i, hc j, hij]
      rw [if_pos hij, F.normA_apply, F.lowner_apply_diag a b he]
      exact hDiag
    · have hne : F.xs a ≠ F.ys b := by
        rw [hr i, hc j]
        intro h
        exact hij (Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel (Int.ofNat_injective h)))
      have hσ : F.xs a % (p : ℤ) = F.ys b % (p : ℤ) := by
        rw [hr i, hc j, armPeriod_emod σ.isLt, armPeriod_emod σ.isLt]
      have hperiod : F.ys b / (p : ℤ) - F.xs a / (p : ℤ) = (j.val : ℤ) - (i.val : ℤ) := by
        rw [hr i, hc j, armPeriod_ediv hp.pos σ.isLt, armPeriod_ediv hp.pos σ.isLt]
      have hUnit := lownerIntVal_zero hpv _ (lownerPeriod_not_dvd F hB a b hne hσ)
      have hFib := lownerNormA_fibre F d p a b hne hσ
      rw [hperiod] at hUnit hFib
      have hz : (((j.val : ℤ) - (i.val : ℤ) : ℤ) : K) ≠ 0 := by
        intro h
        rw [h, AddValuation.map_zero] at hUnit
        exact WithTop.top_ne_coe hUnit
      have h := hOff j.val (hCol j) _ (hc j)
      rw [hcast, ← hFib] at h
      rw [if_neg hij, hcast]
      have he : F.normA (p : K) d a b -
          ((((digits j.val).value - (digits i.val).value) / ((j.val : ℚ) - i.val) : ℚ) : K) =
          (((j.val : ℤ) - (i.val : ℤ) : ℤ) : K)⁻¹ *
            ((((j.val : ℤ) - (i.val : ℤ) : ℤ) : K) * F.normA (p : K) d a b -
              (((digits j.val).value - (digits i.val).value : ℚ) : K)) := by
        rw [mul_sub, inv_mul_cancel_left₀ hz]
        push_cast
        ring
      rw [he, AddValuation.map_mul, AddValuation.map_inv, hUnit, neg_zero, zero_add]
      exact h

end

#print axioms armPhysical_fibre_read

end CatalanCore.Uniform.Content.Generic.UR
