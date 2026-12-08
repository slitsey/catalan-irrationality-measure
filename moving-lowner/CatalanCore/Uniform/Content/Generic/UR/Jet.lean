module

public import CatalanCore.Uniform.Content.Generic.UR.LocalForm
public import CatalanCore.Uniform.Content.Generic.HOL.Data

@[expose] public section

/-!
# Jet operators `Σ_j c_j D^j / j!` on the class forms (spec A8)

`jetWeight J Ω c a N t` is the weight of the pure jet `D^J`.  A jet operator `𝔇 = Σ_{j ≤ J} c_j D^j/j!`
(Lai: `3a·L − b·L∘∂`, the design's `JetOperator` of `HOL/Data`) has the weight
`opWeight = Σ_j c_j · binom(−l, j) · (Ω a (j + l) − hrat c a N (j + l))`, `l = t + 1`
(`fallInt (−l) j = j! · binom(−l, j)`), and the class form `classFormOp = Σ_j (c_j / j!) • classFormG j`.

* `jetWeight_eq_fact_opWeight`: `jetWeight J = J! · opWeight (D^J/J!)`;
* `classFormOp_val`: the valuation `≥ N_C + W − J` of the operator class form (`p > J`);
* `phiLocal_eq_readJetOp` (the bridge to `HOL/Data.phiLocal`): with no window part (`c ≡ 0`) and
  `Ω a s = X s`, the local form `Φ_X` of the HOL(a) design is the operator local form on the germs.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset
open CatalanCore.Uniform.Content.Generic.HOL

noncomputable section

variable {K : Type*} [Field K]

/-- The integer `fallInt (−(1+t)) j = (−1)^j · j! · C(t + j, j)`. -/
lemma fallInt_neg (t j : ℕ) :
    fallInt (-(1 + (t : ℤ))) j = (-1) ^ j * ((j.factorial : ℤ) * ((t + j).choose j : ℕ)) := by
  induction j with
  | zero => simp [fallInt]
  | succ j ih =>
    have ih' : ∏ i ∈ Finset.range j, (-(1 + (t : ℤ)) - i) =
        (-1) ^ j * ((j.factorial : ℤ) * ((t + j).choose j : ℕ)) := ih
    unfold fallInt
    rw [Finset.prod_range_succ, ih']
    have hh := Nat.add_one_mul_choose_eq (t + j) j
    have h : ((t : ℤ) + j + 1) * ((t + j).choose j : ℕ) = ((t + j + 1).choose (j + 1) : ℕ) * ((j : ℤ) + 1) := by
      exact_mod_cast hh
    have e : t + (j + 1) = t + j + 1 := by omega
    rw [e, Nat.factorial_succ, pow_succ]
    push_cast
    linear_combination (-((-1 : ℤ) ^ j) * (j.factorial : ℤ)) * h

/-- The weight of a jet operator: `jetWeight` summed over the orders `j` with the coefficients `c_j`
(Laurent coefficient `l = t + 1`). -/
def opWeight (op : JetOperator K) (Ω : ℤ → ℕ → K) (c : ℤ → K) (a : ℤ) (N : ℕ) (t : ℕ) : K :=
  ∑ j : Fin (op.J + 1), op.c j * (negBinom (t + 1) j : K) *
    (Ω a ((j : ℕ) + 1 + t) - hrat c a N ((j : ℕ) + 1 + t))

/-- **`jetWeight` is `J!` times the weight of the operator `D^J / J!`.** -/
theorem jetWeight_eq_fact_opWeight (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (a : ℤ) (N t : ℕ) :
    jetWeight J Ω c a N t =
      (J.factorial : K) * opWeight ⟨J, Pi.single (Fin.last J) 1⟩ Ω c a N t := by
  unfold opWeight jetWeight
  rw [Finset.sum_eq_single (Fin.last J)]
  · simp only [Pi.single_eq_same, Fin.val_last]
    rw [fallInt_neg]
    unfold negBinom
    have e : t + 1 + J - 1 = t + J := by omega
    rw [e]
    push_cast
    ring
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The class form of a jet operator** `Σ_j c_j D^j / j!`: `Σ_j (c_j / j!) · ℒ_C^{(j)}`. -/
def classFormOp (conf : Conf) (op : JetOperator K) (Ω : ℤ → ℕ → K) (c : ℤ → K) (p : ℕ) (ρ : ℤ) :
    Germs K →ₗ[K] K :=
  ∑ j : Fin (op.J + 1), (op.c j * ((j : ℕ).factorial : K)⁻¹) • classFormG conf j Ω c p ρ

/-- The full point form of a jet operator. -/
def pointFormOp (conf : Conf) (op : JetOperator K) (Ω : ℤ → ℕ → K) (c : ℤ → K) :
    Germs K →ₗ[K] K :=
  ∑ j : Fin (op.J + 1), (op.c j * ((j : ℕ).factorial : K)⁻¹) • pointFormG conf j Ω c

section Val

variable {v : AddValuation K (WithTop ℤ)}

/-- **Valuation of the operator class form** (`p > J`: the factorials are units, `hfact`):
`v ≥ N_C + W − J`, the worst order `J` of the operator. -/
theorem classFormOp_val {conf : Conf} {op : JetOperator K} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ}
    {ρ : ℤ} (hB : Bulk v conf p ρ) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k))
    (hcj : ∀ j, 0 ≤ v (op.c j)) (hfact : ∀ j : Fin (op.J + 1), 0 ≤ v (((j : ℕ).factorial : K)⁻¹))
    {Γ : Germs K} {W : ℤ} (hΓ : ∀ a ∈ conf.cls p ρ, Bd v W (Γ a)) :
    ((conf.netC p ρ + W - op.J : ℤ) : WithTop ℤ) ≤ v (classFormOp conf op Ω c p ρ Γ) := by
  unfold classFormOp
  rw [LinearMap.sum_apply]
  refine AddValuation.map_le_sum v fun j _ => ?_
  rw [LinearMap.smul_apply, smul_eq_mul, AddValuation.map_mul]
  have h1 := classFormG_val (J := j) hB hΩ hc hΓ
  have h2 : 0 ≤ v (op.c j * ((j : ℕ).factorial : K)⁻¹) := by
    rw [AddValuation.map_mul]; exact add_nonneg (hcj j) (hfact j)
  refine le_trans (WithTop.coe_le_coe.mpr ?_) (le_trans h1 (le_add_of_nonneg_left h2))
  have : (j : ℕ) ≤ op.J := Nat.lt_succ_iff.mp j.2
  omega

end Val

/-! ### The bridge to `HOL/Data.phiLocal` -/

lemma sum_Icc_one_eq_range (f : ℕ → K) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, f i = ∑ t ∈ Finset.range m, f (t + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- **Bridge to the HOL(a) design.**  Let `F` be a rational function with pole order `m` at `a` whose
Laurent coefficients are read from the germ data (`hco`: `[u^{−(t+1)}] F = [u^{m−1−t}] (U · Γ)`, the
identity `F = u^{-m} U Γ`).  Then the local form `Φ_X` of `HOL/Data` is the jet-operator local form
(no window part: `c ≡ 0`, constants `Ω a s = X s`):
`phiLocal jet X F a = Σ_j c_j · readJetU m (binom(−(t+1), j) · X_{j+1+t}) U Γ`. -/
theorem phiLocal_eq_readJetOp (jet : JetOperator K) (X : FreeConsts K) (F : RatFunc K) (a : K)
    (m : ℕ) (U Γ : PowerSeries K) (hm : poleOrder F a = m)
    (hco : ∀ t < m, laurCoeff F a (-((t : ℤ) + 1)) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (m - 1 - t), PowerSeries.coeff x.2 U * PowerSeries.coeff x.1 Γ) :
    phiLocal jet X F a =
      ∑ j : Fin (jet.J + 1), jet.c j *
        readJetU m (fun t => (negBinom (t + 1) j : K) * X ((j : ℕ) + 1 + t)) U Γ := by
  unfold phiLocal
  rw [hm, sum_Icc_one_eq_range]
  simp only [readJetU_apply]
  rw [Finset.sum_congr rfl (fun t ht => by
    rw [Nat.cast_succ, hco t (Finset.mem_range.mp ht)])]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  have e : t + 1 + (j : ℕ) = (j : ℕ) + 1 + t := by omega
  rw [e]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

end

end CatalanCore.Uniform.Content.Generic.UR
