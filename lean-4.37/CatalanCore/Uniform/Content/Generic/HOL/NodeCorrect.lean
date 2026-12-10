module

public import CatalanCore.Uniform.Content.Generic.HOL.CorrectInf
public import CatalanCore.Uniform.Content.Generic.UR.Jet

@[expose] public section

/-!
# Correctness of the node-family construction (spec §1.2, §1.4; ledger entry C07)

For a one-sided rational sum with data `D : NodeData K` (twist coefficient `c`, constants `Ω` per pole,
start `k₀`, exact unit scalar, jet operator `Σ_j c_j D^j / j!`) on the weight `conf` (`R = ∏ (t-b)^{ord b}`):

`(D.construction conf kind).form g = D.scalar * (ℒ_𝒫^{op}(polyGerms g) + ℒ_∞^{op}(g))`,

where `ℒ_𝒫^{op} = pointFormOp` (the core's `Σ_P ℒ_P`, summed over the operator's orders) and
`ℒ_∞^{op} = infFormOp` (`Λ_c ∘ Poly` of the core, summed likewise).  For a pure jet (`NodeData.single`,
scalar `J!`) this is `PolyForm.ofGerms (pointFormG conf J Ω c) + infForm kind J k₀ conf` (spec §1.4:
`constructionForm = ℒ_𝒫 ∘ polyGerms + ℒ_∞`).  Only the window `conf.win a = k₀ - 1 - a` at the points
is assumed (the core's `StartOK`, spec C2).
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial CatalanCore.Uniform.Content.Generic.UR

noncomputable section

variable {K : Type*} [Field K]

/-- `Λ_c` of a jet operator `Σ_j c_j D^j / j!` on the polynomial part: `Σ_j (c_j / j!) Λ_c^{(j)}`. -/
def functionalOp (kind : InfKind K) (op : JetOperator K) (k₀ : ℤ) : PolyForm K :=
  ∑ j : Fin (op.J + 1), (op.c j * ((j : ℕ).factorial : K)⁻¹) • kind.functional j k₀

/-- `ℒ_∞ = Λ_c ∘ Poly` of a jet operator. -/
def infFormOp (kind : InfKind K) (op : JetOperator K) (k₀ : ℤ) (conf : Conf) : PolyForm K :=
  (functionalOp kind op k₀) ∘ₗ conf.poly

/-- **The construction of a node family** (spec §1.2): points and orders of `conf`, weight of the pole
coefficients `D.weight`, and `Λ_c` on the polynomial part scaled by the exact unit scalar. -/
def NodeData.construction (D : NodeData K) (conf : Conf) (kind : InfKind K) : Construction K :=
  D.toConstruction conf.pts conf.ord (D.scalar • functionalOp kind D.jet D.k0)

/-- `readJetU` is linear in the weight. -/
theorem readJetU_comb {ι : Type*} (s : Finset ι) (m : ℕ) (σ : K) (β : ι → K) (f : ι → ℕ → K)
    (U Γ : PowerSeries K) :
    readJetU m (fun t => σ * ∑ j ∈ s, β j * f j t) U Γ = σ * ∑ j ∈ s, β j * readJetU m (f j) U Γ := by
  simp only [readJetU_apply]
  calc ∑ t ∈ Finset.range m, (σ * ∑ j ∈ s, β j * f j t) *
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (m - 1 - t), PowerSeries.coeff x.2 U * PowerSeries.coeff x.1 Γ
      = ∑ t ∈ Finset.range m, σ * ∑ j ∈ s, β j * (f j t *
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (m - 1 - t), PowerSeries.coeff x.2 U * PowerSeries.coeff x.1 Γ) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = σ * ∑ j ∈ s, β j * ∑ t ∈ Finset.range m, f j t *
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (m - 1 - t), PowerSeries.coeff x.2 U * PowerSeries.coeff x.1 Γ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]

/-- The weight of a node family in terms of the core's `jetWeight` (CharZero: the `j!` are units). -/
theorem NodeData.weight_eq [CharZero K] (D : NodeData K) (a : ℤ) (t : ℕ) :
    D.weight a (t + 1) = D.scalar * ∑ j : Fin (D.jet.J + 1),
      (D.jet.c j * ((j : ℕ).factorial : K)⁻¹) * jetWeight j D.Ω D.c a (D.k0 - 1 - a).toNat t := by
  unfold NodeData.weight
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold jetWeight jetCoeff
  rw [UR.fallInt_neg t j, winSum_eq_hrat]
  have e1 : t + 1 + (j : ℕ) - 1 = t + (j : ℕ) := by omega
  have e2 : t + 1 + (j : ℕ) = (j : ℕ) + 1 + t := by omega
  rw [e1, e2]
  have hj : ((j : ℕ).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp

/-- **Correctness of the node-family construction** (spec §1.4 for the one-sided rational sums, every jet
operator): the construction's value is the exact unit scalar times `ℒ_𝒫^{op} ∘ polyGerms + ℒ_∞^{op}`.
Hypothesis: the window of the core's `Conf` at each point is `k₀ - 1 - a` (the core's `StartOK`). -/
theorem NodeData.form_correct [CharZero K] (D : NodeData K) (conf : Conf) (kind : InfKind K)
    (hwin : ∀ a ∈ conf.pts, conf.win a = (D.k0 - 1 - a).toNat) (g : K[X]) :
    (D.construction conf kind).form g =
      D.scalar * (pointFormOp conf D.jet D.Ω D.c (polyGerms g) + infFormOp kind D.jet D.k0 conf g) := by
  rw [Construction.form_eq, pointPart_eq_readJet _ conf.win g]
  have hpoly : (D.construction conf kind).Lc
      (polyPart (algebraMap K[X] (RatFunc K) g * wtRF K (D.construction conf kind).pts
        (D.construction conf kind).ord)) =
      D.scalar * infFormOp kind D.jet D.k0 conf g := by
    show (D.scalar • functionalOp kind D.jet D.k0)
      (polyPart (algebraMap K[X] (RatFunc K) g * wtRF K conf.pts conf.ord)) = _
    rw [polyPart_eq_poly]
    rfl
  rw [hpoly, mul_add]
  congr 1
  unfold pointFormOp
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul, pointFormG, formG_apply, Finset.mul_sum, polyGerms,
    LinearMap.pi_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  show readJetU (poleOrdC conf.ord a) (fun t => D.weight a (t + 1)) (Conf.Ureg conf a)
      (jetGerm (a : K) g) = _
  have : (fun t => D.weight a (t + 1)) =
      fun t => D.scalar * ∑ j : Fin (D.jet.J + 1), (D.jet.c j * ((j : ℕ).factorial : K)⁻¹) *
        jetWeight j D.Ω D.c a (conf.win a) t := by
    funext t
    rw [NodeData.weight_eq, hwin a ha]
  rw [this, readJetU_comb]
  simp only [Conf.readJet, Conf.poleOrd, poleOrdC]
  rw [Finset.mul_sum]


/-- The jet operator `D^J / J!` of a single order `J`. -/
def singleJet (K : Type*) [Field K] (J : ℕ) : JetOperator K := ⟨J, fun j => if (j : ℕ) = J then 1 else 0⟩

theorem pointFormOp_single [CharZero K] (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) :
    pointFormOp conf (singleJet K J) Ω c = ((J.factorial : K)⁻¹) • pointFormG conf J Ω c := by
  unfold pointFormOp singleJet
  simp only
  rw [Finset.sum_eq_single (Fin.last J)]
  · simp
  · intro j _ hj
    have : (j : ℕ) ≠ J := fun h => hj (Fin.ext (by simpa using h))
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem functionalOp_single [CharZero K] (kind : InfKind K) (J : ℕ) (k0 : ℤ) :
    functionalOp kind (singleJet K J) k0 = ((J.factorial : K)⁻¹) • kind.functional J k0 := by
  unfold functionalOp singleJet
  simp only
  rw [Finset.sum_eq_single (Fin.last J)]
  · simp
  · intro j _ hj
    have : (j : ℕ) ≠ J := fun h => hj (Fin.ext (by simpa using h))
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Lemma HOL(a), node families, exactly spec §1.4**: for a pure jet `D^J` (Lean normalisation, scalar
`J!`), the construction's value is `ℒ_𝒫(polyGerms g) + ℒ_∞(g)` with the core's `pointFormG` and `infForm`
(`Λ_c ∘ Poly`).  Hypothesis: the window of `conf` at its points is `k₀ − 1 − a` (the core's `StartOK`). -/
theorem NodeData.form_correct_single [CharZero K] (c : ℤ → K) (Ω : ℤ → ℕ → K) (k0 : ℤ) (J : ℕ)
    (conf : Conf) (kind : InfKind K) (hwin : ∀ a ∈ conf.pts, conf.win a = (k0 - 1 - a).toNat) (g : K[X]) :
    ((NodeData.single c Ω k0 J).construction conf kind).form g =
      PolyForm.ofGerms (pointFormG conf J Ω c) g + infForm kind J k0 conf g := by
  rw [NodeData.form_correct _ conf kind hwin g]
  have hf : ((J.factorial : K)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have e1 := pointFormOp_single conf J Ω c
  have e2 := functionalOp_single kind J k0
  have hj : (NodeData.single c Ω k0 J).jet = singleJet K J := rfl
  rw [hj]
  show (J.factorial : K) * (pointFormOp conf (singleJet K J) Ω c (polyGerms g) +
    infFormOp kind (singleJet K J) k0 conf g) = _
  rw [e1]
  unfold infFormOp
  rw [e2]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, infForm, PolyForm.ofGerms]
  field_simp

end

end CatalanCore.Uniform.Content.Generic.HOL
