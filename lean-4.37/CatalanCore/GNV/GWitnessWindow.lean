module

public import CatalanCore.Uniform.NV.Mech.PrimeDilationWitness
public import CatalanCore.Uniform.NV.Mech.PrimeDilationSeedSupport
public import CatalanCore.GNV.GSeparable
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

namespace CatalanCore.GNV

open Polynomial NumberField CatalanCore.Uniform

theorem prodSupport_eval {k : ℕ} {K : Type*} [Field K] (g : Fin k → ℤ[X]) (f : ℤ →+* K) (x : K) :
    ((∏ i, g i).map f).eval x = 0 ↔ ∃ i, ((g i).map f).eval x = 0 := by
  rw [Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff]
  simp

theorem prodSupport_rootSet {k : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (g : Fin k → ℤ[X]) (hm : ∀ i, (g i).Monic) (x : K) :
    x ∈ ((∏ i, g i).map (Int.castRingHom ℚ)).rootSet K ↔
      ∃ i, x ∈ ((g i).map (Int.castRingHom ℚ)).rootSet K := by
  let η := Int.castRingHom ℚ
  let μ := algebraMap ℚ K
  have hF : ((∏ i, g i).map η) ≠ 0 :=
    ((monic_prod_of_monic _ _ (fun i _ => hm i)).map η).ne_zero
  have hg (i : Fin k) : ((g i).map η) ≠ 0 := ((hm i).map η).ne_zero
  have he (f : ℤ[X]) (hf : f.map η ≠ 0) : x ∈ (f.map η).rootSet K ↔
      (f.map (μ.comp η)).eval x = 0 := by
    rw [mem_rootSet_of_ne hf, ← eval_map_algebraMap, map_map]
  change x ∈ ((∏ i, g i).map η).rootSet K ↔ ∃ i, x ∈ ((g i).map η).rootSet K
  simp_rw [he (∏ i, g i) hF, he (g _) (hg _)]
  exact prodSupport_eval g (μ.comp η) x

/-- Prime dilation with integral monic seeds and a mod-`ℓ` witness: the product of the
seeds reduces to the stored polynomials, which have the two Bézout identities (squarefree and
root-free). -/
theorem nvWindow_of_integral_seeds_witness {Pf : PolyFamily} (scale : Pf.ι → ℕ)
    (stride : ℕ) (hstride : 0 < stride) (member : ℕ → Pf.ι) (bad : Finset ℕ)
    {k : ℕ} (seeds : Fin k → ℤ[X]) (hm : ∀ i, (seeds i).Monic)
    (hadm : ∀ p [Fact p.Prime], p ∉ bad → Pf.Adm (member p))
    (hscale : ∀ p [Fact p.Prime], p ∉ bad → scale (member p) = stride * p)
    (chart : ∀ p [Fact p.Prime], p ∉ bad → ∀ x : ℚ,
      Nonempty (PrimeDilationChart seeds p (Pf.evalQ (member p) x)) ∨
        Nonempty (PrimeDilationChart (fun i : Fin 0 => i.elim0) p (Pf.evalQ (member p) x)))
    (ℓ : ℕ) [Fact ℓ.Prime] (stored : Fin k → (ZMod ℓ)[X])
    (hred : ∀ i, (seeds i).map (Int.castRingHom (ZMod ℓ)) = stored i)
    (hbez1 : ∃ a b : (ZMod ℓ)[X],
      a * ∏ i, stored i + b * (∏ i, stored i).derivative = 1)
    (hbez2 : ∃ c d : (ZMod ℓ)[X], c * ∏ i, stored i + d * (X ^ ℓ - X) = 1)
    {μ a b : ℝ} (ha : 0 < a) (hab : a < b) : NVWindow Pf scale μ a b := by
  classical
  let support : ℤ[X] := ∏ i, seeds i
  let F := support.map (Int.castRingHom ℚ)
  have hmon : support.Monic := monic_prod_of_monic _ _ (fun i _ => hm i)
  have hredS : support.map (Int.castRingHom (ZMod ℓ)) = ∏ i, stored i := by
    simp only [support, Polynomial.map_prod, hred]
  have hsepℓ : (support.map (Int.castRingHom (ZMod ℓ))).Separable := by
    obtain ⟨a', b', h⟩ := hbez1
    rw [hredS]
    exact (separable_def' _).mpr ⟨a', b', h⟩
  have hsepQ : F.Separable := separable_rat_of_mod support hmon hsepℓ
  let L := SplittingField F
  letI : NumberField L := {
    to_charZero := by dsimp [L]; infer_instance
    to_finiteDimensional := by dsimp [L]; infer_instance }
  letI : IsGalois ℚ L := IsGalois.of_separable_splitting_field (p := F) hsepQ
  have hsplit : (F.map (algebraMap ℚ L)).Splits := SplittingField.splits F
  obtain ⟨d, hd, hgood⟩ := exists_good_support_reduction support hmon hsepQ
  let extra := Finset.range (d.natAbs + 1)
  have hbd (p : ℕ) (hp : p ∉ bad ∪ extra) : p ∉ bad :=
    fun he => hp (Finset.mem_union_left _ he)
  have hdp (p : ℕ) (hp : p ∉ bad ∪ extra) : ¬ (p : ℤ) ∣ d := by
    intro h
    have hgt : d.natAbs < p := by
      have hn : p ∉ extra := fun he => hp (Finset.mem_union_right _ he)
      simp only [extra, Finset.mem_range, not_lt] at hn
      omega
    obtain ⟨m', hm'⟩ := h
    have hm'' : d.natAbs = p * m'.natAbs := by rw [hm', Int.natAbs_mul, Int.natAbs_natCast]
    have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
    exact (Nat.not_dvd_of_pos_of_lt hpos hgt) ⟨m'.natAbs, hm''⟩
  let D : PrimeDilationDescription L :=
    { familyOf := Pf
      scale := scale
      stride := stride
      stride_pos := hstride
      bad := bad ∪ extra
      k := k
      seeds := seeds
      support := support
      support_monic := hmon
      support_splits := hsplit
      support_roots := prodSupport_rootSet seeds hm
      unitInputs := []
      modulus := 1
      modulus_pos := by decide
      residue := 0
      primitive := 1
      primitive_root := ⟨by simp, fun _ _ => Nat.one_dvd _⟩
      generated := by
        intro σ hσ _
        have he : σ.toAlgHom = (1 : L ≃ₐ[ℚ] L).toAlgHom := by
          apply AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet F)
          intro y hy
          exact hσ ⟨y, hy⟩
        ext y
        exact congrArg (fun τ : L →ₐ[ℚ] L => τ y) he
      good := fun p prime hp => by
        letI : Fact p.Prime := prime
        exact ⟨prime.out.not_dvd_one, hgood p (hdp p hp)⟩
      support_reduction := fun p _ _ y =>
        prodSupport_eval seeds (Int.castRingHom (ZMod p)) y
      member := member
      member_adm := fun p prime hp _ => @hadm p prime (hbd p hp)
      member_scale := fun p prime hp _ => @hscale p prime (hbd p hp)
      chart := fun p prime hp _ => @chart p prime (hbd p hp) }
  obtain ⟨a', b', hab'⟩ := hbez1
  obtain ⟨c', d', hcd'⟩ := hbez2
  have hsurj : Function.Surjective (Polynomial.map (Int.castRingHom (ZMod ℓ))) :=
    Polynomial.map_surjective _ (ZMod.ringHom_surjective _)
  obtain ⟨A, hA⟩ := hsurj a'
  obtain ⟨B, hB⟩ := hsurj b'
  obtain ⟨C, hC⟩ := hsurj c'
  obtain ⟨E, hE⟩ := hsurj d'
  have hw : D.verifyWitness (.prime ℓ A B C E) = true := by
    rw [D.verifyWitness_prime_iff]
    refine ⟨(Fact.out : ℓ.Prime).not_dvd_one, Subsingleton.elim _ _, rfl, ?_, ?_, ?_⟩
    · exact hmon.natDegree_map _
    · change A.map (Int.castRingHom (ZMod ℓ)) * support.map (Int.castRingHom (ZMod ℓ)) +
        B.map (Int.castRingHom (ZMod ℓ)) * (support.map (Int.castRingHom (ZMod ℓ))).derivative = 1
      rw [hA, hB, hredS]
      exact hab'
    · change C.map (Int.castRingHom (ZMod ℓ)) * support.map (Int.castRingHom (ZMod ℓ)) +
        E.map (Int.castRingHom (ZMod ℓ)) * (X ^ ℓ - X) = 1
      rw [hC, hE, hredS]
      exact hcd'
  exact nv_prime_dilation_witness D (.prime ℓ A B C E) hw ha hab

end CatalanCore.GNV
