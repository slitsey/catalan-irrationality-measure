module

public import CatalanCore.Uniform.Content.Generic.UR.Decomp

@[expose] public section

/-!
# The rank bound of a class Gram matrix (F1 Theorem 3.1(5), [F1] A5)

A local form reads only the Taylor coefficients of order `< m_a = poleOrd a` of the test function at the
point `a` (`readJetU` reads `coeff x.1`, `x.1 ≤ m − 1`).  Hence the class form `ℒ_C` of a class `C`
depends on a test function only through `D = Σ_{a ∈ C} m_a` jet coefficients, and the Gram matrix of a
product family factors as `A · W` through the index `Σ_{a ∈ C} Fin m_a` (`classGram_factor`).
Consequently all minors of size `> D` vanish (`classGram_det_eq_zero`, `classHankel_det_eq_zero`).  This is
independent of the weights `wt`, of `Ω`, of the rational part and of the valuation.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset
open scoped Matrix

noncomputable section

section Rank

variable {K : Type*} [Field K]

/-- The constant `β_{i j} = readJetU m wt U (X^{i+j})`. -/
def betaJ (m : ℕ) (wt : ℕ → K) (U : PowerSeries K) (i j : ℕ) : K :=
  readJetU m wt U (PowerSeries.X ^ (i + j))

/-- `readJetU` depends only on the first `m` coefficients. -/
theorem readJetU_congr {m : ℕ} {wt : ℕ → K} {U Γ Γ' : PowerSeries K}
    (h : ∀ k < m, PowerSeries.coeff k Γ = PowerSeries.coeff k Γ') :
    readJetU m wt U Γ = readJetU m wt U Γ' := by
  rw [readJetU_apply, readJetU_apply]
  refine Finset.sum_congr rfl fun t ht => ?_
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 := Finset.mem_antidiagonal.mp hx
  have h2 := Finset.mem_range.mp ht
  rw [h x.1 (by omega)]

/-- The truncation to the first `m` coefficients. -/
def trunc' (m : ℕ) (F : PowerSeries K) : PowerSeries K :=
  ∑ i ∈ range m, PowerSeries.C (PowerSeries.coeff i F) * PowerSeries.X ^ i

lemma coeff_trunc' (m : ℕ) (F : PowerSeries K) (k : ℕ) :
    PowerSeries.coeff k (trunc' m F) = if k < m then PowerSeries.coeff k F else 0 := by
  simp [trunc', map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Finset.sum_ite_eq']

lemma coeff_mul_trunc' (m : ℕ) (F G : PowerSeries K) {k : ℕ} (hk : k < m) :
    PowerSeries.coeff k (F * G) = PowerSeries.coeff k (trunc' m F * trunc' m G) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 := Finset.mem_antidiagonal.mp hx
  rw [coeff_trunc', coeff_trunc', if_pos (by omega), if_pos (by omega)]

/-- `readJetU` of a product depends only on the first `m` coefficients of the factors, bilinearly. -/
theorem readJetU_mul (m : ℕ) (wt : ℕ → K) (U F G : PowerSeries K) :
    readJetU m wt U (F * G) = ∑ i ∈ range m, ∑ j ∈ range m,
      PowerSeries.coeff i F * PowerSeries.coeff j G * betaJ m wt U i j := by
  rw [readJetU_congr (Γ' := trunc' m F * trunc' m G) (fun k hk => coeff_mul_trunc' m F G hk)]
  have : trunc' m F * trunc' m G = ∑ i ∈ range m, ∑ j ∈ range m,
      (PowerSeries.coeff i F * PowerSeries.coeff j G) • (PowerSeries.X ^ (i + j) : PowerSeries K) := by
    unfold trunc'
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [PowerSeries.smul_eq_C_mul, map_mul, pow_add]
    ring
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

lemma jetGerm_mul (a : K) (p q : Polynomial K) :
    jetGerm a (p * q) = jetGerm a p * jetGerm a q := by
  ext k
  simp only [jetGerm, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Polynomial.taylor_mul, Polynomial.coeff_mul]

lemma monoFam_eq_prodFam (K : Type*) [Field K] (h : ℕ) :
    monoFam K h = prodFam (fun r : Fin h => polyGerms (Polynomial.X ^ (r : ℕ)))
      (fun s : Fin h => polyGerms (Polynomial.X ^ (s : ℕ))) := by
  ext r s a : 3
  simp only [monoFam, prodFam, polyGerms, LinearMap.pi_apply, pow_add]
  exact jetGerm_mul _ _ _

/-- The index of the jet coefficients a class form reads: `Σ_{a ∈ C} Fin m_a`. -/
abbrev JetIdx (conf : Conf) (p : ℕ) (ρ : ℤ) := Σ a : (conf.cls p ρ), Fin (conf.poleOrd a.1)

lemma card_jetIdx (conf : Conf) (p : ℕ) (ρ : ℤ) :
    Fintype.card (JetIdx conf p ρ) = ∑ a ∈ conf.cls p ρ, conf.poleOrd a := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_coe_sort (conf.cls p ρ) (fun a => conf.poleOrd a)

/-- **The class Gram matrix of a product family factors through the jet index** `JetIdx`. -/
theorem classGram_factor (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (p : ℕ) (ρ : ℤ) {h : ℕ}
    (f g : Fin h → Germs K) :
    gramG (classFormG conf J Ω c p ρ) (prodFam f g) =
      (Matrix.of fun (r : Fin h) (x : JetIdx conf p ρ) => PowerSeries.coeff (x.2 : ℕ) (f r x.1.1)) *
      (Matrix.of fun (x : JetIdx conf p ρ) (s : Fin h) =>
        ∑ j ∈ range (conf.poleOrd x.1.1), betaJ (conf.poleOrd x.1.1)
          (jetWeight J Ω c x.1.1 (conf.win x.1.1)) (conf.Ureg x.1.1) (x.2 : ℕ) j *
            PowerSeries.coeff j (g s x.1.1)) := by
  ext r s
  simp only [gramG, Matrix.of_apply, Matrix.mul_apply, classFormG, formG_apply, prodFam,
    Conf.readJet]
  rw [Fintype.sum_sigma]
  rw [← Finset.sum_coe_sort (conf.cls p ρ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [readJetU_mul, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (conf.poleOrd a.1),
    PowerSeries.coeff i (f r a.1) * PowerSeries.coeff j (g s a.1) *
      betaJ (conf.poleOrd a.1) (jetWeight J Ω c a.1 (conf.win a.1)) (conf.Ureg a.1) i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Rank bound.**  All minors of size `> D = Σ_{a ∈ C} m_a` of the class Gram matrix of a product family
vanish. -/
theorem classGram_det_eq_zero (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (p : ℕ) (ρ : ℤ) {h : ℕ}
    (f g : Fin h → Germs K) {j : ℕ} (hj : ∑ a ∈ conf.cls p ρ, conf.poleOrd a < j)
    (f' g' : Fin j → Fin h) :
    ((gramG (classFormG conf J Ω c p ρ) (prodFam f g)).submatrix f' g').det = 0 := by
  rw [classGram_factor]
  set A := (Matrix.of fun (r : Fin h) (x : JetIdx conf p ρ) =>
    PowerSeries.coeff (x.2 : ℕ) (f r x.1.1)) with hA
  set W := (Matrix.of fun (x : JetIdx conf p ρ) (s : Fin h) =>
    ∑ j ∈ range (conf.poleOrd x.1.1), betaJ (conf.poleOrd x.1.1)
      (jetWeight J Ω c x.1.1 (conf.win x.1.1)) (conf.Ureg x.1.1) (x.2 : ℕ) j *
        PowerSeries.coeff j (g s x.1.1)) with hW
  have e : (A * W).submatrix f' g' = (A.submatrix f' id) * (W.submatrix id g') := by
    ext i k; simp [Matrix.mul_apply]
  rw [e, det_mul_expand]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hq : ¬ Function.Injective q := by
    intro hinj
    have := Fintype.card_le_of_injective q hinj
    rw [card_jetIdx] at this
    simp at this
    omega
  simp only [Function.Injective, not_forall] at hq
  obtain ⟨i, i', hii, hne⟩ := hq
  rw [Matrix.det_zero_of_column_eq hne (fun k => by simp [hii]), mul_zero]

/-- The rank bound for the class Hankel matrix. -/
theorem classHankel_det_eq_zero (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (p : ℕ) (ρ : ℤ)
    {h j : ℕ} (hj : ∑ a ∈ conf.cls p ρ, conf.poleOrd a < j) (f' g' : Fin j → Fin h) :
    ((gramG (classFormG conf J Ω c p ρ) (monoFam K h)).submatrix f' g').det = 0 := by
  rw [monoFam_eq_prodFam]
  exact classGram_det_eq_zero conf J Ω c p ρ _ _ hj f' g'

end Rank

lemma shiftFam_eq_prodFam (K : Type*) [Field K] (β : K) (h : ℕ) :
    shiftFam β h = prodFam (fun r : Fin h => polyGerms ((Polynomial.X - Polynomial.C β) ^ (r : ℕ)))
      (fun s : Fin h => polyGerms ((Polynomial.X - Polynomial.C β) ^ (s : ℕ))) := by
  ext r s a : 3
  simp only [shiftFam, prodFam, polyGerms, LinearMap.pi_apply, pow_add]
  exact jetGerm_mul _ _ _


section Rel

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- **The class Hankel matrix has the L1 relation with the list truncated at the class rank.**  Let
`D = Σ_{a ∈ C} m_a`.  For any `m` with `min h D ≤ m` the matrix satisfies `MinorRel` with the first `m` rungs
`N_C − J + 2 i` (minors of size `> m` vanish: `j > h`, or `j > D` by the rank bound). -/
theorem classHankel_minorRel_len {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ : ℤ}
    (hB : Bulk v conf p ρ) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k))
    {β : ℤ} (hβ : β % (p : ℤ) = ρ % (p : ℤ)) (h m : ℕ)
    (hm : min h (∑ a ∈ conf.cls p ρ, conf.poleOrd a) ≤ m) :
    MinorRel v (fun i : Fin m => (conf.netC p ρ - J) + 2 * ((i : ℕ) : ℤ))
      (gramG (classFormG conf J Ω c p ρ) (monoFam K h)) := by
  have hshift : ∀ r s : Fin h,
      (((conf.netC p ρ - J) + (r : ℕ) + (s : ℕ) : ℤ) : WithTop ℤ) ≤
        v (gramG (classFormG conf J Ω c p ρ) (shiftFam (β : K) h) r s) := by
    intro r s
    have hbd : ∀ a ∈ conf.cls p ρ, Bd v (((r : ℕ) + (s : ℕ) : ℕ) : ℤ)
        (shiftFam (β : K) h r s a) := by
      intro a ha
      have hdvd := hB.dvd a β (by rw [(Conf.mem_cls.mp ha).2, hβ])
      rw [Int.cast_sub] at hdvd
      exact jetGerm_pow_bd hB.int (by simpa using hdvd) _
    have := classFormG_val (J := J) hB hΩ hc hbd
    refine le_trans (WithTop.coe_le_coe.mpr ?_) this
    push_cast
    omega
  have hz : ∀ j, m < j → ∀ f g : Fin j → Fin h,
      ((gramG (classFormG conf J Ω c p ρ) (shiftFam (β : K) h)).submatrix f g).det = 0 := by
    intro j hj f g
    by_cases hjh : h < j
    · exact det_zero_of_card_lt (v := v) hjh _ f g
    · have hD : ∑ a ∈ conf.cls p ρ, conf.poleOrd a < j := by omega
      rw [shiftFam_eq_prodFam]
      exact classGram_det_eq_zero conf J Ω c p ρ _ _ hD f g
  have hrel : MinorRel v (fun i : Fin m => (conf.netC p ρ - J) + 2 * ((i : ℕ) : ℤ))
      (gramG (classFormG conf J Ω c p ρ) (shiftFam (β : K) h)) :=
    MinorRel.lin_of_entries (m := m) _ _ hshift hz
  rw [gram_mono _ (β : K)]
  have hβint : 0 ≤ v (β : K) := hB.int β
  exact MinorRelOn.mul_integral (Umat_nonneg hB.int hβint h) (fun r s => by
    rw [Matrix.transpose_apply]; exact Umat_nonneg hB.int hβint h s r) hrel

end Rel

end

end CatalanCore.Uniform.Content.Generic.UR
