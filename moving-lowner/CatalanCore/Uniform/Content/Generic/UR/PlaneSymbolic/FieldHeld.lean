module

public import CatalanCore.Uniform.Content.Generic.UR.LownerJointMomentsKernel
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Plane symbolic read, N3: rank drops under evaluation (Lemma R), the held count on a
projective line is `c - rank` over any field (Lemma H), and reduced fractions over `ℚ[X]`
(Lemma L).  Pure field algebra; nothing here is evaluated by the kernel. -/

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR
open Matrix
open scoped Classical

/-! ### Lemma R -/

theorem planeRank_map_le {R F : Type*} [CommRing R] [Field F] {r c : ℕ}
    (ι : R →+* F) (hι : Function.Injective ι) (ev : R →+* ℚ) (B : Matrix (Fin r) (Fin c) R) :
    (B.map ev).rank ≤ (B.map ι).rank := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨rows, cols, _, _, hd⟩ := au_rank_ordered_minor (B.map ev)
  have h1 : ((B.map ev).submatrix rows cols).det = ev (B.submatrix rows cols).det := by
    rw [RingHom.map_det]
    rfl
  have h2 : (B.submatrix rows cols).det ≠ 0 := by
    intro h
    apply hd
    rw [h1, h, map_zero]
  have h3 : ((B.map ι).submatrix rows cols).det = ι (B.submatrix rows cols).det := by
    rw [RingHom.map_det]
    rfl
  have h4 := au_minor_zero_of_rank_lt (B.map ι) rows cols hlt
  rw [h3] at h4
  exact h2 (hι (by rw [h4, map_zero]))

/-! ### Lemma H -/

section Held

variable {K : Type} [Field K]

/-- The functional `x ↦ μ · (mass load) + ν · (value load)`. -/
def planeLineFunctional {c : Type*} [Fintype c] (load : c → K × K) (μ ν : K) :
    (c → K) →ₗ[K] K where
  toFun x := μ * ∑ i, (load i).1 * x i + ν * ∑ i, (load i).2 * x i
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hv (i : c) : (load i).2 * (a * x i) = a * ((load i).2 * x i) := by ring
    have hm (i : c) : (load i).1 * (a * x i) = a * ((load i).1 * x i) := by ring
    simp only [hv, hm, ← Finset.mul_sum]
    ring

/-- The block with the line functional appended as a last row. -/
def planeLineAugment {r c : ℕ} (B : Matrix (Fin r) (Fin c) K) (load : Fin c → K × K)
    (μ ν : K) : Matrix (Fin (r + 1)) (Fin c) K :=
  Matrix.of fun i j => Fin.snoc (α := fun _ : Fin (r + 1) => K) (fun k => B k j)
    (μ * (load j).1 + ν * (load j).2) i

/-- `|M|` minus one when some moment is not killed by the line, else `|M|`. -/
noncomputable def planeHeldLine (ms : List (K × K)) (μ ν : K) : ℕ :=
  ms.length - if ∃ m ∈ ms, μ * m.1 + ν * m.2 ≠ 0 then 1 else 0

private def planeHeldSpace {r c : Type*} [Fintype c]
    (B : Matrix r c K) (load : c → K × K) (μ ν : K) : Submodule K (c → K) :=
  B.mulVecLin.ker ⊓ (planeLineFunctional load μ ν).ker

private theorem plane_load_restrict_zero_iff {r c : Type*} [Fintype c]
    (B : Matrix r c K) (load : c → K × K) (μ ν : K) {d : ℕ}
    (e : (Fin d → K) ≃ₗ[K] B.mulVecLin.ker) :
    (planeLineFunctional load μ ν).comp B.mulVecLin.ker.subtype = 0 ↔
      ∀ m ∈ lownerJointKernelMomentsField B load e, μ * m.1 + ν * m.2 = 0 := by
  let L := (planeLineFunctional load μ ν).comp B.mulVecLin.ker.subtype
  have htest (i : Fin d) : L (e (Pi.single i 1)) = 0 ↔
      μ * ((fun j => (load j).1) ⬝ᵥ (e (Pi.single i 1)).val) +
        ν * ((fun j => (load j).2) ⬝ᵥ (e (Pi.single i 1)).val) = 0 := by
    change μ * ∑ i_1, (load i_1).1 * (e (Pi.single i 1)).val i_1 +
      ν * ∑ i_1, (load i_1).2 * (e (Pi.single i 1)).val i_1 = 0 ↔ _
    rfl
  constructor
  · intro h m hm
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    simpa only using (htest i).mp (by rw [show L = 0 from h, LinearMap.zero_apply])
  · intro h
    let b := (Pi.basisFun K (Fin d)).map e
    apply b.ext
    intro i
    have ht := h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hi := (htest i).mpr ht
    simpa only [b, Module.Basis.map_apply, Pi.basisFun_apply, LinearMap.zero_apply] using hi

private theorem plane_side_held_finrank {r c : Type*} [Fintype c]
    (B : Matrix r c K) (load : c → K × K) (μ ν : K) {d : ℕ}
    (e : (Fin d → K) ≃ₗ[K] B.mulVecLin.ker) :
    planeHeldLine (lownerJointKernelMomentsField B load e) μ ν =
      Module.finrank K (planeHeldSpace B load μ ν) := by
  let W := planeHeldSpace B load μ ν
  let L := (planeLineFunctional load μ ν).comp B.mulVecLin.ker.subtype
  have hW : W ≤ B.mulVecLin.ker := inf_le_left
  have hKer : W.comap B.mulVecLin.ker.subtype = L.ker := by
    ext x
    simp [W, L, planeHeldSpace, x.property]
  have hDim := (Submodule.comapSubtypeEquivOfLe hW).finrank_eq
  rw [hKer] at hDim
  have hSize : Module.finrank K B.mulVecLin.ker = d := by
    rw [← e.finrank_eq, Module.finrank_pi_fintype]
    simp
  have hDrop := L.finrank_range_add_finrank_ker
  rw [hSize, hDim] at hDrop
  by_cases hL : L = 0
  · rw [hL, LinearMap.range_zero, finrank_bot, zero_add] at hDrop
    have hh := (plane_load_restrict_zero_iff B load μ ν e).mp hL
    have ha : ¬ ∃ m ∈ lownerJointKernelMomentsField B load e, μ * m.1 + ν * m.2 ≠ 0 := by
      rintro ⟨m, hm, hne⟩
      exact hne (hh m hm)
    unfold planeHeldLine
    rw [if_neg ha]
    simpa only [Nat.sub_zero, lownerJointKernelMoments_lengthField] using hDrop.symm
  · have hOnto : Function.Surjective L := by
      obtain ⟨a, ha⟩ : ∃ a, L a ≠ 0 := by
        by_contra! h
        exact hL (LinearMap.ext h)
      intro y
      refine ⟨(y / L a) • a, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ ha]
    rw [LinearMap.range_eq_top.mpr hOnto, finrank_top, Module.finrank_self] at hDrop
    have hh : ¬ ∀ m ∈ lownerJointKernelMomentsField B load e, μ * m.1 + ν * m.2 = 0 :=
      mt (plane_load_restrict_zero_iff B load μ ν e).mpr hL
    push_neg at hh
    unfold planeHeldLine
    rw [if_pos hh]
    simp only [lownerJointKernelMoments_lengthField]
    change 1 + Module.finrank K (planeHeldSpace B load μ ν) = d at hDrop
    omega

private theorem plane_augment_ker {r c : ℕ} (B : Matrix (Fin r) (Fin c) K)
    (load : Fin c → K × K) (μ ν : K) :
    (planeLineAugment B load μ ν).mulVecLin.ker = planeHeldSpace B load μ ν := by
  ext x
  change ((planeLineAugment B load μ ν).mulVec x = 0) ↔
    B.mulVec x = 0 ∧ planeLineFunctional load μ ν x = 0
  have hload : (planeLineAugment B load μ ν).mulVec x (Fin.last r) =
      planeLineFunctional load μ ν x := by
    simp only [planeLineAugment, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.snoc_last,
      planeLineFunctional, LinearMap.coe_mk, AddHom.coe_mk, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  have hrows (i : Fin r) :
      (planeLineAugment B load μ ν).mulVec x i.castSucc = B.mulVec x i := by
    simp [planeLineAugment, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.snoc]
  constructor
  · intro h
    constructor
    · funext i
      simpa only [hrows, Pi.zero_apply] using congrFun h i.castSucc
    · simpa only [hload, Pi.zero_apply] using congrFun h (Fin.last r)
  · rintro ⟨hB, hL⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [hload, Pi.zero_apply] using hL
    · simpa only [hrows, Pi.zero_apply] using congrFun hB j

theorem planeHeldLine_rank {r c d : ℕ} (B : Matrix (Fin r) (Fin c) K) (load : Fin c → K × K)
    (μ ν : K) (e : (Fin d → K) ≃ₗ[K] B.mulVecLin.ker) :
    planeHeldLine (lownerJointKernelMomentsField B load e) μ ν =
      c - (planeLineAugment B load μ ν).rank := by
  rw [plane_side_held_finrank, ← plane_augment_ker]
  have hd := (planeLineAugment B load μ ν).mulVecLin.finrank_range_add_finrank_ker
  simp only [Matrix.finrank_range_mulVecLin, Module.finrank_pi_fintype, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hd
  omega

theorem planeKernel_length_rank {r c d : ℕ} (B : Matrix (Fin r) (Fin c) K)
    (load : Fin c → K × K) (e : (Fin d → K) ≃ₗ[K] B.mulVecLin.ker) :
    (lownerJointKernelMomentsField B load e).length = c - B.rank := by
  rw [lownerJointKernelMoments_lengthField]
  have hB := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at hB
  have hSize : Module.finrank K B.mulVecLin.ker = d := by
    rw [← e.finrank_eq, Module.finrank_pi_fintype]
    simp
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at hB
  omega

theorem planeHeldLine_smul (ms : List (K × K)) (μ ν k : K) (hk : k ≠ 0) :
    planeHeldLine ms (k * μ) (k * ν) = planeHeldLine ms μ ν := by
  have h : ∀ m : K × K, k * μ * m.1 + k * ν * m.2 = k * (μ * m.1 + ν * m.2) := by
    intro m; ring
  unfold planeHeldLine
  simp only [h, ne_eq, mul_eq_zero, hk, false_or]

end Held

/-! ### Lemma L -/

theorem planeLevel_reduced (ζ : FractionRing (Polynomial ℚ)) :
    ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧ IsCoprime P Q ∧ (P = 0 → Q = 1) ∧
      ζ = algebraMap _ _ P / algebraMap _ _ Q := by
  by_cases hz : ζ = 0
  · refine ⟨0, 1, one_ne_zero, isCoprime_one_right, fun _ => rfl, ?_⟩
    simp [hz]
  · refine ⟨IsFractionRing.num (Polynomial ℚ) ζ, (IsFractionRing.den (Polynomial ℚ) ζ : Polynomial ℚ),
      nonZeroDivisors.coe_ne_zero _, ?_, ?_, (IsFractionRing.mk'_num_den' _ ζ).symm⟩
    · exact (IsFractionRing.num_den_reduced (Polynomial ℚ) ζ).isCoprime
    · intro h0
      exfalso
      apply hz
      rw [← IsFractionRing.mk'_num_den' (Polynomial ℚ) ζ, h0]
      simp

private noncomputable def planeReducedPair (ζ : FractionRing (Polynomial ℚ)) :
    Polynomial ℚ × Polynomial ℚ :=
  (Classical.choose (planeLevel_reduced ζ),
    Classical.choose (Classical.choose_spec (planeLevel_reduced ζ)))

private theorem planeReducedPair_spec (ζ : FractionRing (Polynomial ℚ)) :
    (planeReducedPair ζ).2 ≠ 0 ∧ IsCoprime (planeReducedPair ζ).1 (planeReducedPair ζ).2 ∧
      ((planeReducedPair ζ).1 = 0 → (planeReducedPair ζ).2 = 1) ∧
      ζ = algebraMap _ _ (planeReducedPair ζ).1 / algebraMap _ _ (planeReducedPair ζ).2 :=
  Classical.choose_spec (Classical.choose_spec (planeLevel_reduced ζ))

/-- The reduced projective line of a level at `t`: `(-(P t), Q t)`. -/
noncomputable def planeReducedLine (ζ : FractionRing (Polynomial ℚ)) (t : ℚ) : ℚ × ℚ :=
  (-((planeReducedPair ζ).1.eval t), (planeReducedPair ζ).2.eval t)

theorem planeReducedLine_ne (ζ : FractionRing (Polynomial ℚ)) (t : ℚ) :
    (planeReducedLine ζ t).1 ≠ 0 ∨ (planeReducedLine ζ t).2 ≠ 0 := by
  obtain ⟨_, ⟨a, b, h⟩, _, _⟩ := planeReducedPair_spec ζ
  have h2 := congrArg (Polynomial.eval t) h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at h2
  by_contra hc
  push_neg at hc
  simp only [planeReducedLine, neg_eq_zero] at hc
  rw [hc.1, hc.2] at h2
  simp at h2

theorem planeReducedLine_zero (t : ℚ) :
    planeReducedLine (0 : FractionRing (Polynomial ℚ)) t = (0, 1) := by
  obtain ⟨hQ, _, h0, hζ⟩ := planeReducedPair_spec (0 : FractionRing (Polynomial ℚ))
  have hQ' : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (planeReducedPair 0).2 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) _)).mpr hQ
  have hP : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (planeReducedPair 0).1 = 0 := by
    have := hζ.symm
    rw [div_eq_zero_iff] at this
    exact this.resolve_right hQ'
  have hP0 : (planeReducedPair 0).1 = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) _)).mp hP
  simp [planeReducedLine, hP0, h0 hP0]

#print axioms planeRank_map_le
#print axioms planeHeldLine_rank
#print axioms planeKernel_length_rank
#print axioms planeHeldLine_smul
#print axioms planeLevel_reduced
#print axioms planeReducedLine_ne
#print axioms planeReducedLine_zero

end CatalanCore.Uniform.Content.Generic.UR
