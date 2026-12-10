module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaGaussPencil
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaGaussDigit
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFinite
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaOddPole
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaWildAffine
public import OAI.NumberTheory.Catalan.Estimates.OddPhysicalCombination
public import CatalanMeasure.Parametric.OddLogBounds
public import CatalanMeasure.GenD.Normalizer

/-! # Beta law, pole and odd-prime bounds (CB01)

Verbatim copies (renamed `betaLaw...`) of the pure Gauss-pencil valuation bounds that live in
frozen modules:
* `RowBetaGaussSmallOdd.lean` lines 16-74: `betaGaussRat_ge`, `betaGaussDet_entries`,
  `betaGaussOdd_log_valuation`;
* `RowBetaGaussPhysical.lean` lines 17-208 (the whole module body);
* `RowBetaGaussPole.lean` lines 17-121 (the whole module body, B11 pole bound).
Only the names changed.
-/

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric CatalanMeasure.GenD
  OAI.InternalCatalan
open GaussField Matrix Finset
open scoped BigOperators

noncomputable section

theorem betaLawGaussRat_ge {p : ℕ} [Fact p.Prime] (q : ℚ) (e : ℤ)
    (h : e ≤ padicValRat p q) : (e : WithTop ℤ) ≤ gaussVal p Unit (betaGaussRat p q) := by
  by_cases hz : q = 0
  · rw [hz,map_zero,AddValuation.map_zero]
    exact le_top
  · rw [betaGaussRat_valuation p q hz,WithTop.coe_le_coe]
    exact h

theorem betaLawGaussDet_entries {p : ℕ} [Fact p.Prime] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaussK p Unit)) (e : ℤ)
    (h : ∀ i j, (e : WithTop ℤ) ≤ gaussVal p Unit (A i j)) :
    (((n : ℤ)*e : ℤ) : WithTop ℤ) ≤ gaussVal p Unit A.det := by
  classical
  rw [Matrix.det_apply']
  apply AddValuation.map_le_sum
  intro σ _
  rw [AddValuation.map_mul]
  have hsign : gaussVal p Unit ((Equiv.Perm.sign σ : ℤ) : GaussK p Unit) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs,AddValuation.map_neg]
  rw [hsign,zero_add]
  have hp (s : Finset (Fin n)) :
      (((s.card : ℤ)*e : ℤ) : WithTop ℤ) ≤ gaussVal p Unit (∏ j ∈ s, A (σ j) j) := by
    induction s using Finset.induction_on with
    | empty => simp [AddValuation.map_one]
    | @insert j s hj ih =>
        rw [Finset.prod_insert hj,Finset.card_insert_of_notMem hj,AddValuation.map_mul]
        have hleft : (((s.card+1 : ℕ) : ℤ)*e : ℤ) = e+(s.card : ℤ)*e := by push_cast; ring
        rw [hleft,WithTop.coe_add]
        exact add_le_add (h (σ j) j) ih
  simpa only [card_univ,Fintype.card_fin] using hp univ

theorem betaLawGaussOdd_log_valuation (S : BetaScheme) (N : ℕ) {p : ℕ} [hp : Fact p.Prime]
    (hp₂ : p ≠ 2) :
    let P := betaParametersAt S N
    (((P.n 1 : ℤ)*(-6*(Nat.log p (P.H 1) : ℤ)) : ℤ) : WithTop ℤ) ≤
      gaussVal p Unit (betaRawGaussMatrix p S N).det := by
  let P := betaParametersAt S N
  let e : ℤ := -6*(Nat.log p (P.H 1) : ℤ)
  apply betaLawGaussDet_entries _ e
  intro i j
  have hb := paramFilteredEntryRat_odd_prime_log_lower P hp₂ 0 1 i.val j.val j.isLt
  have h1 : padicValNat p 1 = 0 := by
    rw [Nat.padicValNat_def]
    exact padicValNat.eq_zero_of_not_dvd (fun h => hp.out.ne_one (Nat.dvd_one.mp h))
  have hb' : e ≤ padicValRat p (filteredEntryRat P 0 1 i.val j.val) := by
    simpa [e,h1] using hb
  have hbase := betaLawGaussRat_ge _ _ hb'
  have hc : 0 ≤ padicValRat p (filteredCatalanCoeffRat P 1 i.val j.val) :=
    rational_valuation_nonneg_of_den_ne_zero (catalan_matrix_den P hp₂ i j)
  have hslope : 0 ≤ gaussVal p Unit (betaGaussRat p (filteredCatalanCoeffRat P 1 i.val j.val)) := by
    exact betaLawGaussRat_ge _ 0 hc
  have hX := add_nonneg (betaGaussX_nonneg p) hslope
  rw [← AddValuation.map_mul] at hX
  have he : (e : WithTop ℤ) ≤ 0 := by
    exact_mod_cast (show e ≤ 0 by dsimp [e]; have := Int.natCast_nonneg (Nat.log p (P.H 1)); omega)
  simp only [betaRawGaussMatrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.map_apply,CatalanMeasure.Parametric.measureCatalanMatrix,
    CatalanMeasure.Parametric.measureBaseMatrix,Matrix.of_apply]
  exact (le_min (he.trans hX) hbase).trans (AddValuation.map_add _ _ _)

section

variable {p : ℕ} [Fact p.Prime]


def betaLawGaussAffineRat (a b : ℚ) : GaussK p Unit :=
  betaWildAffine (a : ℚ_[p]) (b : ℚ_[p])

theorem betaLawGaussAffineRat_ge {a b : ℚ} {e : ℤ}
    (ha : e ≤ padicValRat p a) (hb : e ≤ padicValRat p b) :
    (e : WithTop ℤ) ≤ gaussVal p Unit (betaLawGaussAffineRat (p := p) a b) := by
  have ha' := betaLawGaussRat_ge a e ha
  have hb' := betaLawGaussRat_ge b e hb
  have hs : (e : WithTop ℤ) ≤ gaussVal p Unit (betaGaussRat p (b-a)) := by
    rw [map_sub,sub_eq_add_neg]
    apply (le_min hb' _).trans (AddValuation.map_add _ _ _)
    rwa [AddValuation.map_neg]
  unfold betaLawGaussAffineRat betaWildAffine
  rw [← Rat.cast_sub]
  change _ ≤ gaussVal p Unit (betaGaussRat p a + betaGaussX p * betaGaussRat p (b-a))
  apply (le_min ha' _).trans (AddValuation.map_add _ _ _)
  rw [AddValuation.map_mul]
  simpa using add_le_add (betaGaussX_nonneg p) hs

theorem betaLawGaussAffineRat_sum {I : Type*} (s : Finset I) (a b : I → ℚ) :
    betaLawGaussAffineRat (p := p) (∑ i ∈ s, a i) (∑ i ∈ s, b i) =
      ∑ i ∈ s, betaLawGaussAffineRat (p := p) (a i) (b i) := by
  simpa only [betaLawGaussAffineRat,Rat.cast_sum] using
    (betaWildAffine_sum (p := p) s (fun i => (a i : ℚ_[p])) (fun i => (b i : ℚ_[p])))

theorem betaLawGaussAffineRat_mul_left (s a b : ℚ) :
    betaLawGaussAffineRat (p := p) (s*a) (s*b) =
      betaGaussRat p s * betaLawGaussAffineRat (p := p) a b := by
  simp only [betaLawGaussAffineRat,Rat.cast_mul,betaWildAffine_mul_left]
  rfl

private theorem betaLawGaussDet_expand_columns {n : ℕ} {I : Fin n → Type*} [∀ j, Fintype (I j)]
    (a : (i j : Fin n) → I j → GaussK p Unit) :
    (Matrix.of fun i j : Fin n => ∑ u, a i j u).det =
      ∑ f : ∀ j, I j, (Matrix.of fun i j : Fin n => a i j (f j)).det := by
  classical
  simp only [Matrix.det_apply',Matrix.of_apply,Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem betaLawGaussDet_factor_columns {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaussK p Unit)) (c : Fin n → GaussK p Unit) :
    (Matrix.of fun i j : Fin n => A i j*c j).det = (∏ j, c j)*A.det := by
  rw [Matrix.det_apply',Matrix.det_apply',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply]
  rw [Finset.prod_mul_distrib]
  ring

private theorem betaLawGaussVal_product {I : Type*} (s : Finset I) (a : I → GaussK p Unit)
    (w : I → ℕ) (h : ∀ i ∈ s, ((-(w i : ℤ) : ℤ) : WithTop ℤ) ≤ gaussVal p Unit (a i)) :
    ((-((∑ i ∈ s, w i : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ gaussVal p Unit (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddValuation.map_one]
  | @insert j s hj ih =>
      rw [Finset.prod_insert hj,Finset.sum_insert hj,AddValuation.map_mul,
        Nat.cast_add,neg_add,WithTop.coe_add]
      exact add_le_add (h j (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem betaLawGaussPhysical_exceptional_count {n R B C e : ℕ}
    (U₀ U₁ : Fin R → Fin n → ℚ) (W₀ W₁ : Fin B → Fin n → ℚ)
    (I₀ I₁ : Fin C → Fin n → ℚ) (V : Fin e → Fin n → ℚ)
    (c : Fin n → oddPhysicalIndex R B C) (u : ∀ j, oddPhysicalChoice e (c j))
    (hdet : (Matrix.of fun i j : Fin n => betaLawGaussAffineRat (p := p)
      (oddPhysicalVector U₀ W₀ I₀ V (c j) (u j) i)
      (oddPhysicalVector U₁ W₁ I₁ V (c j) (u j) i)).det ≠ 0) :
    (oddPhysicalExceptionalSet c u).card ≤ e := by
  classical
  let f := fun j => oddPhysicalExceptionalTag (c j) (u j)
  have h := card_le_card_of_injOn f
    (s := oddPhysicalExceptionalSet c u) (t := univ.image (some : Fin e → Option (Fin e)))
    (by
      intro j hj
      have hp : (f j).isSome = true := (mem_filter.mp hj).2
      cases hf : f j with
      | none => simp [hf] at hp
      | some l => exact mem_image.mpr ⟨l,mem_univ _,rfl⟩)
    (by
      intro i hi j hj hij
      have hp : (f i).isSome = true := (mem_filter.mp hi).2
      cases hf : f i with
      | none => simp [hf] at hp
      | some l =>
        by_contra hn
        apply hdet
        apply Matrix.det_zero_of_column_eq hn
        intro r
        have hi₀ := oddPhysicalVector_of_exceptional U₀ W₀ I₀ V (c i) (u i) l hf
        have hi₁ := oddPhysicalVector_of_exceptional U₁ W₁ I₁ V (c i) (u i) l hf
        have hj₀ := oddPhysicalVector_of_exceptional U₀ W₀ I₀ V (c j) (u j) l (hij.symm.trans hf)
        have hj₁ := oddPhysicalVector_of_exceptional U₁ W₁ I₁ V (c j) (u j) l (hij.symm.trans hf)
        simp only [Matrix.of_apply,hi₀,hi₁,hj₀,hj₁])
  simpa only [card_image_of_injective _ (Option.some_injective (Fin e)),
    card_univ,Fintype.card_fin] using h

private theorem betaLawGaussPhysical_minor {n R B C e : ℕ}
    (U₀ U₁ : Fin R → Fin n → ℚ) (W₀ W₁ : Fin B → Fin n → ℚ)
    (I₀ I₁ : Fin C → Fin n → ℚ) (V : Fin e → Fin n → ℚ)
    (a : Fin C → Fin e → ℚ)
    (h₀ : ∀ j (u : oddPhysicalChoice e j) r, 0 ≤ padicValRat p (oddPhysicalVector U₀ W₀ I₀ V j u r))
    (h₁ : ∀ j (u : oddPhysicalChoice e j) r, 0 ≤ padicValRat p (oddPhysicalVector U₁ W₁ I₁ V j u r))
    (ha : ∀ j l, ((a j l).den : ZMod p) ≠ 0)
    (c : Fin n → oddPhysicalIndex R B C) (hc : Function.Injective c) :
    ((-((min (2*n) (min (n+R) (2*R+B+e)) : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      gaussVal p Unit (Matrix.of fun i j : Fin n => betaLawGaussAffineRat (p := p)
        (oddPhysicalColumn p U₀ W₀ I₀ V a (c j) i) (oddPhysicalColumn p U₁ W₁ I₁ V a (c j) i)).det := by
  classical
  have hex (i j : Fin n) :
      betaLawGaussAffineRat (p := p) (oddPhysicalColumn p U₀ W₀ I₀ V a (c j) i)
        (oddPhysicalColumn p U₁ W₁ I₁ V a (c j) i) =
      ∑ u : oddPhysicalChoice e (c j), betaLawGaussAffineRat (p := p)
        (oddPhysicalVector U₀ W₀ I₀ V (c j) u i) (oddPhysicalVector U₁ W₁ I₁ V (c j) u i) *
          betaGaussRat p (oddPhysicalScalar p a (c j) u) := by
    rw [oddPhysicalColumn_expansion,oddPhysicalColumn_expansion,betaLawGaussAffineRat_sum]
    apply sum_congr rfl
    intro u _
    rw [mul_comm (oddPhysicalVector U₀ W₀ I₀ V (c j) u i),
      mul_comm (oddPhysicalVector U₁ W₁ I₁ V (c j) u i),betaLawGaussAffineRat_mul_left,mul_comm]
  simp_rw [hex]
  rw [betaLawGaussDet_expand_columns]
  apply AddValuation.map_le_sum
  intro u _
  let X := Matrix.of (fun i j : Fin n => betaLawGaussAffineRat (p := p)
    (oddPhysicalVector U₀ W₀ I₀ V (c j) (u j) i) (oddPhysicalVector U₁ W₁ I₁ V (c j) (u j) i))
  let s := fun j => betaGaussRat p (oddPhysicalScalar p a (c j) (u j))
  change _ ≤ gaussVal p Unit (Matrix.of fun i j : Fin n => X i j*s j).det
  rw [betaLawGaussDet_factor_columns]
  by_cases hz : X.det = 0
  · rw [hz,mul_zero,AddValuation.map_zero]
    exact le_top
  have hE := betaLawGaussPhysical_exceptional_count U₀ U₁ W₀ W₁ I₀ I₁ V c u hz
  have hw : (∑ j, oddPhysicalLoss (c j) (u j)) ≤ min (2*n) (min (n+R) (2*R+B+e)) := by
    rw [oddPhysical_total_loss_eq]
    have hs := oddPhysical_counts_le_size c u
    have hr := oddPhysical_retained_count_le c hc
    have hb := oddPhysical_paired_count_le c hc
    omega
  have hS := betaLawGaussVal_product univ s (fun j => oddPhysicalLoss (c j) (u j))
    (fun j _ => betaLawGaussRat_ge _ _ (oddPhysicalScalar_valuation_lower a ha (c j) (u j)))
  have hX : 0 ≤ gaussVal p Unit X.det := by
    have h := betaLawGaussDet_entries X 0 (fun i j =>
      betaLawGaussAffineRat_ge (p := p) (h₀ (c j) (u j) i) (h₁ (c j) (u j) i))
    simpa only [mul_zero,WithTop.coe_zero] using h
  have hw' : ((-((min (2*n) (min (n+R) (2*R+B+e)) : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      (-((∑ j, oddPhysicalLoss (c j) (u j)) : ℕ) : ℤ) := by
    rw [WithTop.coe_le_coe]
    exact neg_le_neg (by exact_mod_cast hw)
  rw [AddValuation.map_mul]
  exact hw'.trans (hS.trans (le_add_of_nonneg_right hX))

/-- B11's selector count on columns affine in the free companion.
The coefficient and the exceptional direction of each selector
are the same as in the rational pole proof. -/
theorem betaLawGaussPhysical_combination {n R B C e : ℕ}
    (U₀ U₁ : Fin R → Fin n → ℚ) (W₀ W₁ : Fin B → Fin n → ℚ)
    (I₀ I₁ : Fin C → Fin n → ℚ) (V : Fin e → Fin n → ℚ)
    (a : Fin C → Fin e → ℚ) (g : oddPhysicalIndex R B C → Fin n → ℚ)
    (h₀ : ∀ j (u : oddPhysicalChoice e j) r, 0 ≤ padicValRat p (oddPhysicalVector U₀ W₀ I₀ V j u r))
    (h₁ : ∀ j (u : oddPhysicalChoice e j) r, 0 ≤ padicValRat p (oddPhysicalVector U₁ W₁ I₁ V j u r))
    (ha : ∀ j l, ((a j l).den : ZMod p) ≠ 0)
    (hg : ∀ j k, ((g j k).den : ZMod p) ≠ 0) :
    ((-((min (2*n) (min (n+R) (2*R+B+e)) : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      gaussVal p Unit (Matrix.of fun i j : Fin n => ∑ t, betaLawGaussAffineRat (p := p)
        (oddPhysicalColumn p U₀ W₀ I₀ V a t i) (oddPhysicalColumn p U₁ W₁ I₁ V a t i) *
          betaGaussRat p (g t j)).det := by
  classical
  rw [betaLawGaussDet_expand_columns]
  apply AddValuation.map_le_sum
  intro c _
  let X := Matrix.of (fun i j : Fin n => betaLawGaussAffineRat (p := p)
      (oddPhysicalColumn p U₀ W₀ I₀ V a (c j) i) (oddPhysicalColumn p U₁ W₁ I₁ V a (c j) i))
  change _ ≤ gaussVal p Unit (Matrix.of fun i j : Fin n => X i j * betaGaussRat p (g (c j) j)).det
  rw [betaLawGaussDet_factor_columns]
  by_cases hc : Function.Injective c
  · have hX := betaLawGaussPhysical_minor U₀ U₁ W₀ W₁ I₀ I₁ V a h₀ h₁ ha c hc
    have hC : 0 ≤ gaussVal p Unit (∏ j, betaGaussRat p (g (c j) j)) := by
      simpa using betaLawGaussVal_product univ (fun j => betaGaussRat p (g (c j) j))
        (fun _ => 0) (fun j _ => by
          simpa using betaLawGaussRat_ge _ 0 (rational_valuation_nonneg_of_den_ne_zero (hg (c j) j)))
    rw [AddValuation.map_mul]
    exact hX.trans (le_add_of_nonneg_left hC)
  · simp only [Function.Injective,not_forall] at hc
    obtain ⟨i,j,hij,hne⟩ := hc
    have hX : X.det = 0 := by
      apply Matrix.det_zero_of_column_eq hne
      intro r
      simp only [X,Matrix.of_apply,hij]
    rw [hX,mul_zero,AddValuation.map_zero]
    exact le_top



private theorem betaLawRawGaussMatrix_affine (S : BetaScheme) (N : ℕ)
    (i j : Fin ((betaParametersAt S N).n 1)) :
    betaRawGaussMatrix p S N i j =
      betaLawGaussAffineRat (p := p) (betaRawMatrix S N 0 i j) (betaRawMatrix S N 1 i j) := by
  let P := betaParametersAt S N
  simp only [betaRawGaussMatrix,betaRawMatrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.map_apply,CatalanMeasure.Parametric.measureCatalanMatrix,
    CatalanMeasure.Parametric.measureBaseMatrix,Matrix.of_apply]
  rw [filteredEntryRat_affine P 1]
  simp [betaLawGaussAffineRat,betaWildAffine,betaGaussRat,P]
  ring

private theorem betaLawRawGaussMatrix_physical {I : Type*} [Fintype I]
    (S : BetaScheme) (N : ℕ)
    (U W : I → Fin ((betaParametersAt S N).n 1) → ℚ)
    (g : I → Fin ((betaParametersAt S N).n 1) → ℚ)
    (hU : ∀ i j, betaRawMatrix S N 0 i j = ∑ t, U t i*g t j)
    (hW : ∀ i j, betaRawMatrix S N 1 i j = ∑ t, W t i*g t j) :
    betaRawGaussMatrix p S N =
      Matrix.of fun i j => ∑ t, betaLawGaussAffineRat (p := p) (U t i) (W t i)*betaGaussRat p (g t j) := by
  ext i j
  rw [betaLawRawGaussMatrix_affine,hU,hW,betaLawGaussAffineRat_sum,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_comm (U t i),mul_comm (W t i),betaLawGaussAffineRat_mul_left,mul_comm]

private theorem betaLawRawGaussMatrix_lowerPole (S : BetaScheme) (N : ℕ) (hp₂ : p ≠ 2)
    (hH : (betaParametersAt S N).H 1 < p^2)
    (hg : 2*(betaParametersAt S N).g 1 < (betaParametersAt S N).n 1) :
    ((-(lowerPrimeLoss (betaParametersAt S N) 1 p : ℤ) : ℤ) : WithTop ℤ) ≤
      gaussVal p Unit (betaRawGaussMatrix p S N).det := by
  let P := betaParametersAt S N
  let U := fun z => lowerRetainedVector P z 1 p
  let W := fun z => lowerPairedVector P z 1 p
  let I : Fin 0 → Fin (P.n 1) → ℚ := fun j => Fin.elim0 j
  let a : Fin 0 → Fin 0 → ℚ := fun j => Fin.elim0 j
  let g : lowerPhysicalIndex P 1 p → Fin (P.n 1) → ℚ := fun j k => lowerFilteredCoeff j k
  have hz (z : ℚ) (hz : (((p:ℚ)*z).den : ZMod p) ≠ 0) :
      ∀ j (u : oddPhysicalChoice 0 j) r, 0 ≤ padicValRat p (oddPhysicalVector (U z) (W z) I I j u r) :=
    oddPhysicalVector_valuation_nonneg _ _ _ _
      (lowerRetainedVector_den_ne_zero hp₂ hH z hz)
      (betaLowerPairedVector_den_ne_zero hp₂ hg z hz)
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  have hm (z : ℚ) (i j : Fin (P.n 1)) :
      betaRawMatrix S N z i j = ∑ t, oddPhysicalColumn p (U z) (W z) I I a t i*g t j :=
    filteredEntry_eq_lower_physical_sum z i j
  have h := betaLawGaussPhysical_combination (p := p) (U 0) (U 1) (W 0) (W 1) I I I a g
    (hz 0 (by simp)) (hz 1 (by simp)) (fun j => Fin.elim0 j) (fun j k => by simp [g])
  rw [betaLawRawGaussMatrix_physical S N _ _ g (hm 0) (hm 1)]
  simpa only [lowerPhysical_loss_eq] using h

private theorem betaLawRawGaussMatrix_upperPole (S : BetaScheme) (N : ℕ) (hp₂ : p ≠ 2)
    (hH : (betaParametersAt S N).H 1 < p^2) (hpH : p ≤ (betaParametersAt S N).H 1)
    (hH₂ : (betaParametersAt S N).H 1 ≤ 2*p)
    (hg : 2*(betaParametersAt S N).g 1 < (betaParametersAt S N).n 1)
    (hb : (betaParametersAt S N).b 1 < p)
    (hL : (betaParametersAt S N).H 1-p ≤ (betaParametersAt S N).L 1) :
    ((-(upperPrimeLoss (betaParametersAt S N) 1 p : ℤ) : ℤ) : WithTop ℤ) ≤
      gaussVal p Unit (betaRawGaussMatrix p S N).det := by
  let P := betaParametersAt S N
  let U := fun z => paramUpperRetainedVector P z p 1
  let W := fun z => paramUpperPairedVector P z p 1
  let I := fun z => paramUpperIntegralVector P z p 1
  let V := paramUpperExceptionalVector P p 1
  let a := paramUpperExceptionalCoeff P p 1
  let g := upperFilteredCoeff P 1 p
  have hz (z : ℚ) (hz : (z.den : ZMod p) ≠ 0) :
      ∀ j u r, 0 ≤ padicValRat p (oddPhysicalVector (U z) (W z) (I z) V j u r) :=
    oddPhysicalVector_valuation_nonneg _ _ _ _
      (betaUpperRetainedVector_den_ne_zero P hp₂ hH z hz)
      (betaUpperPairedVector_den_ne_zero P hg hp₂ hH₂ z hz)
      (betaUpperIntegralVector_den_ne_zero P hg hp₂ (by decide) hpH hH₂ z hz)
      (paramUpperExceptionalVector_den_ne_zero P)
  have hm (z : ℚ) (i j : Fin (P.n 1)) :
      betaRawMatrix S N z i j = ∑ t, oddPhysicalColumn p (U z) (W z) (I z) V a t i*g t j :=
    filteredEntry_eq_upper_physical_sum P (by decide) hH₂ hb hL z i j
  have h := betaLawGaussPhysical_combination (p := p) (U 0) (U 1) (W 0) (W 1) (I 0) (I 1) V a g
    (hz 0 (by simp)) (hz 1 (by simp)) (paramUpperExceptionalCoeff_den_ne_zero P)
    (upperFilteredCoeff_den P)
  rw [betaLawRawGaussMatrix_physical S N _ _ g (hm 0) (hm 1)]
  simpa only [upperPrimeLoss] using h

/-- The B11 pole bound for the actual formal compiled pencil. -/
theorem betaLawRawGaussMatrix_finitePole (S : BetaScheme) (N : ℕ) (hp₂ : p ≠ 2)
    (hH : (betaParametersAt S N).H 1 < p^2) (hpH : p ≤ (betaParametersAt S N).H 1)
    (hg : 2*(betaParametersAt S N).g 1 < (betaParametersAt S N).n 1) :
    ((-(betaFinitePoleLoss (betaParametersAt S N) p : ℤ) : ℤ) : WithTop ℤ) ≤
      gaussVal p Unit (betaRawGaussMatrix p S N).det := by
  let P := betaParametersAt S N
  unfold betaFinitePoleLoss
  by_cases hl : 2*p ≤ P.H 1
  · rw [if_pos hl]
    exact betaLawRawGaussMatrix_lowerPole S N hp₂ hH hg
  · rw [if_neg hl]
    have hℓ : P.H 1 < 2*p := lt_of_not_ge hl
    by_cases hu : P.b 1 < p ∧ P.H 1-p ≤ P.L 1
    · exact betaLawRawGaussMatrix_upperPole S N hp₂ hH hpH hℓ.le hg hu.1 hu.2
    · rw [betaUpperLoss_trivial P p hℓ (by omega),Nat.cast_mul,Nat.cast_ofNat]
      apply le_trans _ (betaRawGaussMatrix_digit S N hp₂ hH)
      rw [WithTop.coe_le_coe]
      change -(2*(P.n 1 : ℤ)) ≤ ((P.n 1-betaFiniteRank S N p : ℕ) : ℤ) - 2*(P.n 1 : ℤ)
      have h : 0 ≤ ((P.n 1-betaFiniteRank S N p : ℕ) : ℤ) := Int.natCast_nonneg _
      linarith only [h]


end

end

end CatalanCore.Uniform.Content.Generic.UR
