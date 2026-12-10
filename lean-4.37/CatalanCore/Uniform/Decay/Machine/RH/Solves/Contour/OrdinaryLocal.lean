module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OrdinaryModelContinuity
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RawExact
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem endOrder_mem_marked {P : Parameters} (C : Curve P) {p : ℝ × (Fin 4 → ℝ)}
    (hp : p ∈ C.toEnds.endOrder) : (p.1 : ℂ) ∈ marked C := by
  simp only [Ends.endOrder,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h <;> subst p <;> simp [marked]

theorem ordinaryModel_type {P : Parameters} (C : Curve P) (I : Fin 9) (U : Set ℂ)
    (hU : IsOpen U) (hUi : U ∉ cobounded ℂ) (hmark : U ⊆ (marked C)ᶜ)
    (hUI : ∀ z ∈ U, z.re ∈ C.interval I) (κ t : ℂ) (o : Offset P) (parity : Fin 2)
    (hw : ∀ z ∈ U, ∀ a, AnalyticAt ℂ (weights P o parity κ t I a) z ∧ weights P o parity κ t I a z ≠ 0)
    (r : Fin 4) : ModelRowOn C.toEnds ((offset P o).n : ℤ) U (weights P o parity κ t)
      (fun a z => ordinaryModel P I κ t o parity z r a) := by
  constructor
  · intro a z hz
    exact (SimpleEnd.frame_entry_analytic (ordinaryModel_analyticAt P I κ t o parity hz.2 (hw z hz.1)) r a).differentiableAt.differentiableWithinAt
  · intro J x hx hxU a
    exact ordinaryModel_jump C I U hU hUI κ t o parity (fun z hz a => (hw z hz a).2) J x hx hxU r a
  · intro p hp hpU
    exact False.elim (hmark hpU (endOrder_mem_marked C hp))
  · intro hz
    exact False.elim (hmark hz (by simp [marked]))
  · intro hi
    exact False.elim (hUi hi)

noncomputable def ordinary_local {P : Parameters} (C : Curve P) (δ : ℝ) (D : Lenses)
    (I : Fin 9) (U : Set ℂ) (hU : IsOpen U) (hUi : U ∉ cobounded ℂ)
    (hmark : U ⊆ (marked C)ᶜ) (hUI : ∀ z ∈ U, z.re ∈ C.interval I)
    (hw : ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 → ∀ o parity z, z ∈ U → ∀ a,
      AnalyticAt ℂ (weights P o parity κ t I a) z ∧ weights P o parity κ t I a z ≠ 0)
    (F : ℕ → ℂ → ℂ → Offset P → ℂ → Mat)
    (hF : ∀ (j : ℕ) (t k : ℂ), ‖t‖ = 1 → ‖k‖ ≤ Real.exp (-δ*j) → ∀ (o : Offset P),
      SimpleEnd.ExactFrame U (Beta.tuple P j o) t k (F j t k o))
    (hlim : ∀ K : Set ℂ, IsCompact K → K ⊆ U \ marked C → ∀ ε > 0,
      ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) →
      ∀ o z, z ∈ K → z.im ≠ 0 →
        ‖normalizedFrame P C D F j t k o z-ordinaryModel P I (gapPhase C j) t o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ z‖ ≤ ε)
    (hinv : ∀ K : Set ℂ, IsCompact K → K ⊆ U \ marked C → ∀ ε > 0,
      ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) →
      ∀ o z, z ∈ K → z.im ≠ 0 →
        ‖(normalizedFrame P C D F j t k o z)⁻¹-(ordinaryModel P I (gapPhase C j) t o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ z)⁻¹‖ ≤ ε) :
    Local P C δ D U where
  open_set := hU
  F := F
  M := ordinaryModel P I
  start := 0
  unit := fun j _ t ht k hk o z hz him => (hF j t k ht hk o).unit z hz him
  holomorphic := fun j _ t ht k hk o => (hF j t k ht hk o).holo
  exact := fun j _ t ht k hk V hV hVU o v hv => (hF j t k ht hk o).quotient hV hVU hv
  converse := fun j _ t ht k hk V hV hVU o h hh => (hF j t k ht hk o).multiply hV hVU hh
  marked_bound := by
    constructor
    · intro p hp
      have hm : (p.val : ℂ) ∈ marked C := by fin_cases p <;> simp [marked]
      exact False.elim (hmark hp hm)
    · exact fun hi => False.elim (hUi hi)
  model_unit := fun κ t hκ ht o parity z hz _ => ordinaryModel_unit P I κ t o parity z (fun a => (hw κ t hκ ht o parity z hz a).2)
  model_holo := fun κ t hκ ht o parity z hz =>
    (ordinaryModel_analyticAt P I κ t o parity hz.2 (hw κ t hκ ht o parity z hz.1)).differentiableAt.differentiableWithinAt
  model_type := fun κ t hκ ht o parity r => ordinaryModel_type C I U hU hUi hmark hUI κ t o parity (hw κ t hκ ht o parity) r
  model_bounded := by
    intro K hK hKU
    obtain ⟨B,hB,hbound⟩ := ordinaryModel_bounded I hK
      (fun o parity a z hz => (hw 1 1 (by simp) (by simp) o parity z (hKU hz).1 a).1.continuousAt.continuousWithinAt)
      (fun κ t hκ ht o parity a z hz => (hw κ t hκ ht o parity z (hKU hz).1 a).2)
    exact ⟨B,hB,fun κ t hκ ht o parity z hz _ => hbound κ t hκ ht o parity z hz⟩
  model_continuous := by
    intro K hK hKU κ t hκ ht ε hε
    have he := ordinaryModel_continuous I hK
      (fun o parity a z hz => (hw 1 1 (by simp) (by simp) o parity z (hKU hz).1 a).1.continuousAt.continuousWithinAt)
      (fun κ t hκ ht o parity a z hz => (hw κ t hκ ht o parity z (hKU hz).1 a).2) hκ ht hε
    filter_upwards [he] with p hp
    exact fun o parity z hz _ => hp o parity z hz
  normalization := fun hi => False.elim (hUi hi)
  model_normalization := fun hi => False.elim (hUi hi)
  limit := hlim
  inverse_limit := hinv

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof


