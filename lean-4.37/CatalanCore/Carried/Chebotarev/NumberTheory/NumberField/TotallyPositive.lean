/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import CatalanCore.Carried.Chebotarev.Algebra.Order.Ring.Units

set_option autoImplicit true

public section

open NumberField InfinitePlace

namespace NumberField

variable {K : Type*} [Field K]

/-- An element of a number field is **totally positive** when it is strictly positive under every
real embedding `K →+* ℝ` (equivalently, at every real infinite place `w`). For a totally complex
field the condition is vacuous; the content is at the real places. -/
def IsTotallyPositive (x : K) : Prop :=
  ∀ (w : InfinitePlace K) (hw : w.IsReal), 0 < embedding_of_isReal hw x

/-- Introduction and elimination form of `IsTotallyPositive`: total positivity is exactly strict
positivity at every real infinite place. -/
@[simp, grind =] theorem isTotallyPositive_iff {x : K} :
    IsTotallyPositive x ↔ ∀ (w : InfinitePlace K) (hw : w.IsReal), 0 < embedding_of_isReal hw x :=
  Iff.rfl





/-- Every nonzero square is totally positive: at each real place its value is the square of a
nonzero real. -/
theorem isTotallyPositive_sq {x : K} (hx : x ≠ 0) : IsTotallyPositive (x ^ 2) :=
  isTotallyPositive_iff.mpr fun w hw => by
    rw [map_pow]; exact sq_pos_iff.mpr ((map_ne_zero _).mpr hx)




/-- The subgroup of **totally positive units** of `Kˣ`: the intersection, over the real infinite
places `w`, of the preimages of the positive units of `ℝ` under the real embedding `w`. It is the
kernel of the sign (signature) map on units, and controls the comparison between the narrow class
group `Cl⁺(K)` and the ordinary class group `Cl(K)`. -/
noncomputable def totallyPositiveUnits : Subgroup Kˣ :=
  ⨅ (w : InfinitePlace K) (hw : w.IsReal),
    (Units.posSubgroup ℝ).comap (Units.map (embedding_of_isReal hw).toMonoidHom)

/-- A unit lies in `totallyPositiveUnits` exactly when its underlying field element is totally
positive. -/
@[simp]
theorem mem_totallyPositiveUnits {u : Kˣ} :
    u ∈ totallyPositiveUnits ↔ IsTotallyPositive (u : K) := by
  simp only [totallyPositiveUnits, Subgroup.mem_iInf, Subgroup.mem_comap,
    Units.mem_posSubgroup, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    isTotallyPositive_iff]


/-- A **totally complex** field has no real infinite places. As a `simp` lemma this discharges the
vacuous real-place hypotheses in totally-positive statements: `IsTotallyPositive x` then reduces to
`True` (via `isTotallyPositive_iff`), so total positivity is automatic for every element. -/
@[simp] theorem not_isReal_of_isTotallyComplex [IsTotallyComplex K] (w : InfinitePlace K) :
    ¬ w.IsReal :=
  not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w)

/-- For a totally complex field every unit is (vacuously) totally positive:
`totallyPositiveUnits = ⊤`. -/
@[simp] theorem totallyPositiveUnits_eq_top [IsTotallyComplex K] :
    totallyPositiveUnits (K := K) = ⊤ := by
  ext u; simp

variable [NumberField K]

/-- The subgroup of **totally positive integer units** of `(𝓞 K)ˣ`: the preimage of
`totallyPositiveUnits` under the inclusion `(𝓞 K)ˣ → Kˣ`, i.e. the integer units whose image in `K`
is totally positive. It is the kernel of the integer-unit signature map; the signatures realized by
units — the quotient of `(𝓞 K)ˣ` by this subgroup — are the archimedean input to the comparison
between the narrow and ordinary class groups. -/
noncomputable def totallyPositiveIntegerUnits : Subgroup (𝓞 K)ˣ :=
  totallyPositiveUnits.comap (Units.map (algebraMap (𝓞 K) K).toMonoidHom)

omit [NumberField K] in
/-- Membership in `totallyPositiveIntegerUnits` is total positivity of the image in `K`. -/
@[simp] theorem mem_totallyPositiveIntegerUnits {u : (𝓞 K)ˣ} :
    u ∈ totallyPositiveIntegerUnits ↔ IsTotallyPositive (algebraMap (𝓞 K) K (u : 𝓞 K)) := by
  simp only [totallyPositiveIntegerUnits, Subgroup.mem_comap, mem_totallyPositiveUnits,
    Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]


omit [NumberField K] in
/-- For a totally complex field every integer unit is (vacuously) totally positive:
`totallyPositiveIntegerUnits = ⊤`. -/
@[simp] theorem totallyPositiveIntegerUnits_eq_top [IsTotallyComplex K] :
    totallyPositiveIntegerUnits (K := K) = ⊤ := by
  ext u; simp

/-- **Every residue class modulo a nonzero ideal contains a nonzero totally positive integer.**
Adding a large enough multiple of the square of a nonzero element of `H` makes every real embedding
of `a` positive without moving `a` out of its class modulo `H`.

This is the archimedean adjustment behind any construction that has to reconcile an ideal-theoretic
congruence with the real places, such as choosing a coprime representative of a narrow ideal class
or a generator congruent to one modulo a ray-class modulus. -/
theorem exists_isTotallyPositive_sub_mem {H : Ideal (𝓞 K)} (hH : H ≠ ⊥) (a : 𝓞 K) :
    ∃ b : 𝓞 K, b ≠ 0 ∧ b - a ∈ H ∧ IsTotallyPositive (b : K) := by
  classical
  obtain ⟨q, hqH, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH
  -- The square of a nonzero element of `H` lies in `H` and is totally positive.
  have hpH : q ^ 2 ∈ H := by rw [sq]; exact Ideal.mul_mem_left H q hqH
  have hppos : IsTotallyPositive ((q ^ 2 : 𝓞 K) : K) := by
    simpa only [map_pow] using
      isTotallyPositive_sq (K := K) (RingOfIntegers.coe_ne_zero_iff.mpr hq0)
  set B : ℝ := ∑ w : {w : InfinitePlace K // w.IsReal},
    |embedding_of_isReal w.property (a : K)| / embedding_of_isReal w.property
        ((q ^ 2 : 𝓞 K) : K) with hB
  -- Any natural number exceeding `B` clears the negative values of `a` at every real place.
  have key : ∀ m : ℕ, B < m → IsTotallyPositive ((a + (m : 𝓞 K) * q ^ 2 : 𝓞 K) : K) := by
    intro m hm w hw
    have hpw : 0 < embedding_of_isReal hw ((q ^ 2 : 𝓞 K) : K) := hppos w hw
    have hle : |embedding_of_isReal hw (a : K)| /
        embedding_of_isReal hw ((q ^ 2 : 𝓞 K) : K) ≤ B := by
      rw [hB]
      exact Finset.single_le_sum (f := fun v : {w : InfinitePlace K // w.IsReal} =>
          |embedding_of_isReal v.property (a : K)| / embedding_of_isReal v.property
              ((q ^ 2 : 𝓞 K) : K))
        (fun v _ => div_nonneg (abs_nonneg _) (hppos v.val v.property).le)
        (a := (⟨w, hw⟩ : {w : InfinitePlace K // w.IsReal})) (Finset.mem_univ _)
    have hlt : |embedding_of_isReal hw (a : K)| <
        m * embedding_of_isReal hw ((q ^ 2 : 𝓞 K) : K) :=
      (div_lt_iff₀ hpw).mp (hle.trans_lt hm)
    have hval : embedding_of_isReal hw ((a + (m : 𝓞 K) * q ^ 2 : 𝓞 K) : K) =
        embedding_of_isReal hw (a : K) + m * embedding_of_isReal hw ((q ^ 2 : 𝓞 K) : K) := by
      push_cast
      simp
    rw [hval]
    have := neg_abs_le (embedding_of_isReal hw (a : K))
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt B
  -- One of two consecutive shifts is nonzero, and both are large enough.
  set m : ℕ := if a + (n : 𝓞 K) * q ^ 2 = 0 then n + 1 else n with hm
  have hmB : B < m := by
    rw [hm]
    split_ifs with h
    · exact hn.trans (by push_cast; linarith)
    · exact hn
  refine ⟨a + (m : 𝓞 K) * q ^ 2, ?_, by simpa using H.mul_mem_left _ hpH, key m hmB⟩
  rw [hm]
  split_ifs with h
  · have hshift : a + ((n + 1 : ℕ) : 𝓞 K) * q ^ 2 =
        (a + (n : 𝓞 K) * q ^ 2) + q ^ 2 := by
      push_cast
      ring
    rw [hshift, h, zero_add]
    exact pow_ne_zero 2 hq0
  · exact h

/-- **The signed product formula at a totally positive element.** For a totally positive `x` the
product of `w x ^ mult w` over the infinite places is the norm itself, and not merely its absolute
value as in `InfinitePlace.prod_eq_abs_norm`: at a real place total positivity identifies `w x`
with the value of the corresponding real embedding, and a complex place contributes a conjugate
pair, whose product is a square. -/
private theorem norm_eq_prod_of_isTotallyPositive {x : K} (hpos : IsTotallyPositive x) :
    ((Algebra.norm ℚ x : ℚ) : ℝ) = ∏ w : InfinitePlace K, w x ^ mult w := by
  classical
  -- Compare in `ℂ`, where the norm is the product over all the embeddings, then descend to `ℝ`.
  have key : ((Algebra.norm ℚ x : ℚ) : ℂ) =
      ((∏ w : InfinitePlace K, w x ^ mult w : ℝ) : ℂ) := by
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x), Algebra.norm_eq_prod_embeddings ℚ ℂ x,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ : K →+* ℂ => φ x)
        (fun σ : K →ₐ[ℚ] ℂ => σ x) (fun φ => by simp [RingHom.equivRatAlgHom]),
      ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ : K →+* ℂ => φ x),
      Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun w _ => ?_
    by_cases hw : IsReal w
    · -- A real place has a single embedding above it, namely `embedding w`.
      have hcard : (Finset.univ.filter fun φ : K →+* ℂ => InfinitePlace.mk φ = w).card = 1 := by
        rw [InfinitePlace.card_filter_mk_eq, hw.mult_eq_one]
      have hmem : embedding w ∈ Finset.univ.filter fun φ : K →+* ℂ => InfinitePlace.mk φ = w := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mk_embedding]
      rw [Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hmem, fun y hy => Finset.card_le_one.mp hcard.le y hy _ hmem⟩,
        Finset.prod_singleton, hw.mult_eq_one, pow_one, ← embedding_of_isReal_apply hw]
      -- Total positivity identifies the real embedding with the place.
      have hval : w x = embedding_of_isReal hw x := by
        rw [← norm_embedding_of_isReal hw, Real.norm_eq_abs, abs_of_pos (hpos w hw)]
      rw [hval]
    · -- A complex place has the conjugate pair `embedding w`, `conj (embedding w)` above it.
      have hne : embedding w ≠ ComplexEmbedding.conjugate (embedding w) := fun h =>
        hw (isReal_iff.mpr (ComplexEmbedding.isReal_iff.mpr h.symm))
      have hsub : ({embedding w, ComplexEmbedding.conjugate (embedding w)} : Finset (K →+* ℂ)) ⊆
          Finset.univ.filter fun φ : K →+* ℂ => InfinitePlace.mk φ = w := by
        intro φ hφ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hφ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hφ with rfl | rfl
        · exact mk_embedding w
        · rw [mk_conjugate_eq]; exact mk_embedding w
      have hcard : (Finset.univ.filter fun φ : K →+* ℂ => InfinitePlace.mk φ = w).card = 2 := by
        rw [InfinitePlace.card_filter_mk_eq, (not_isReal_iff_isComplex.mp hw).mult_eq_two]
      rw [(Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])).symm,
        Finset.prod_pair hne, ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, norm_embedding_eq,
        (not_isReal_iff_isComplex.mp hw).mult_eq_two]
  exact_mod_cast key

/-- **The norm of a totally positive element is nonnegative.**

Over a totally complex field the hypothesis is vacuous (`not_isReal_of_isTotallyComplex`), so the
conclusion holds for every `x` there, including `x = 0` whose norm is `0`. -/
theorem norm_nonneg_of_isTotallyPositive {x : K} (hpos : IsTotallyPositive x) :
    0 ≤ Algebra.norm ℚ x := by
  -- Against `prod_eq_abs_norm`, the signed product formula says the absolute value costs nothing.
  have hreal := norm_eq_prod_of_isTotallyPositive hpos
  rw [InfinitePlace.prod_eq_abs_norm] at hreal
  have habs : |Algebra.norm ℚ x| = Algebra.norm ℚ x := by exact_mod_cast hreal.symm
  exact abs_eq_self.mp habs

/-- **The norm of a nonzero totally positive element is positive.**

Over a totally complex field the hypothesis `IsTotallyPositive x` is vacuous
(`not_isReal_of_isTotallyComplex`), so this covers imaginary quadratic fields as a special case. -/
theorem norm_pos_of_isTotallyPositive {x : K} (hx : x ≠ 0) (hpos : IsTotallyPositive x) :
    0 < Algebra.norm ℚ x :=
  lt_of_le_of_ne (norm_nonneg_of_isTotallyPositive hpos)
    (Ne.symm ((Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ K)).mpr hx))

/-- `totallyPositiveUnits` has **finite index** in `Kˣ`: it is a finite intersection, over the real
infinite places, of the finite-index preimages of the positive units of `ℝ` (via the general
`Units.instFiniteIndexPosSubgroup` and `Subgroup.instFiniteIndexComap`). -/
instance finiteIndex_totallyPositiveUnits : (totallyPositiveUnits (K := K)).FiniteIndex := by
  rw [totallyPositiveUnits, iInf_subtype']
  exact Subgroup.finiteIndex_iInf fun _ => inferInstance

end NumberField
