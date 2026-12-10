module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.ModelType
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Shear
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RawExact

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Matrix Metric Bornology CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem normalizer_offset_eq (P : Parameters) (o : Offset P) (z : ℂ) :
    normalizer ((offset P o).n : ℤ) z = inftyPowers P o z := by
  simp only [normalizer, inftyPowers, zpow_natCast]

theorem local_of_scalar {P : Parameters} (C : Curve P) (δ : ℝ) (D : Lenses)
    {R : ℝ} (hR : 1 < R) (hL : -C.uL ≤ R) (hM : C.m₂ ≤ R)
    (F : ℕ → ℂ → ℂ → Offset P → ℂ → Mat)
    (s t : ℕ → ℂ → ℂ → Offset P → ℂ → ℂ) (start : ℕ)
    (hF : ∀ j ≥ start, ∀ q : ℂ, ‖q‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
      ∀ o : Offset P, SimpleEnd.ExactFrame (exterior R) (Beta.tuple P j o) q k (F j q k o))
    (hN : ∀ j ≥ start, ∀ q : ℂ, ‖q‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
      ∀ o z, z ∈ exterior R → z.im ≠ 0 → normalizedFrame P C D F j q k o z =
        modelShear ((offset P o).n : ℤ) z (s j q k o z) (t j q k o z))
    (hsmall : ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ q : ℂ, ‖q‖ = 1 → ∀ k : ℂ,
      ‖k‖ ≤ Real.exp (-δ * j) → ∀ o z, z ∈ exterior R → z.im ≠ 0 →
        ‖s j q k o z‖ + ‖t j q k o z‖ ≤ ε)
    (hnorm : ∀ j ≥ start, ∀ q : ℂ, ‖q‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
      ∀ o : Offset P, Tendsto (fun z : ℂ => F j q k o z * Matrix.diagonal
        (![z ^ (-((Beta.tuple P j o).n : ℤ)), z⁻¹, 1, z ^ (Beta.tuple P j o).n] : Fin 4 → ℂ))
        (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 (outerConstant C j))) :
    Nonempty (Local P C δ D (exterior R)) := by
  have hR0 : 0 < R := lt_trans zero_lt_one hR
  have hz0 (z : ℂ) (hz : z ∈ exterior R) : z ≠ 0 := exterior_nonzero hR0.le hz
  refine ⟨{
    open_set := exterior_open R
    F := F
    M := fun _ _ o _ z => model ((offset P o).n : ℤ) z
    start := start
    unit := ?_
    holomorphic := ?_
    exact := ?_
    converse := ?_
    marked_bound := ?_
    model_unit := ?_
    model_holo := ?_
    model_type := ?_
    model_bounded := ?_
    model_continuous := ?_
    normalization := fun _ => hnorm
    model_normalization := ?_
    limit := ?_
    inverse_limit := ?_
  }⟩
  · intro j hj q hq k hk o z hz him
    exact (hF j hj q hq k hk o).unit z hz him
  · intro j hj q hq k hk o
    exact (hF j hj q hq k hk o).holo
  · intro j hj q hq k hk V hV hVU o v hv
    exact (hF j hj q hq k hk o).quotient hV hVU hv
  · intro j hj q hq k hk V hV hVU o h hh
    exact (hF j hj q hq k hk o).multiply hV hVU hh
  · constructor
    · intro p hp
      fin_cases p <;> simp only [exterior, mem_setOf_eq] at hp <;> norm_num at hp <;> linarith
    · intro _
      let r : ℝ := (R + 1)⁻¹
      have hr : 0 < r := inv_pos.mpr (by linarith)
      have hrI : r⁻¹ = R + 1 := by simp only [r, inv_inv]
      have hcontain : ∀ z : ℂ, r⁻¹ < ‖z‖ → z ∈ exterior R := by intro z hz; rw [hrI] at hz; change R < ‖z‖; linarith
      refine ⟨r, hr, hcontain, 2, by norm_num, ?_⟩
      filter_upwards [hsmall 1 zero_lt_one, eventually_ge_atTop start] with j hjS hj
      intro q hq k hk o z hz him
      have hzU := hcontain z hz
      change ‖normalizedFrame P C D F j q k o z * inftyPowers P o z‖ ≤ 2 ∧ _
      rw [hN j hj q hq k hk o z hzU him]
      rw [← normalizer_offset_eq P o z]
      rw [modelShear_normalized _ (hz0 z hzU)]
      have hb := shear_norms (s j q k o z) (t j q k o z)
      have hs := hjS q hq k hk o z hzU him
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · intro κ q hκ hq o parity z hz him
    exact model_unit _ (hz0 z hz)
  · intro κ q hκ hq o parity z hz
    exact (model_analytic ((offset P o).n : ℤ) (hz0 z hz.1)).differentiableAt.differentiableWithinAt
  · intro κ q hκ hq o parity r
    exact model_row C hR0 hL hM o parity κ q ((offset P o).n : ℤ) r
  · intro K hK hKU
    have hK0 : (0 : ℂ) ∉ K := fun hz => (hz0 0 (hKU hz).1) rfl
    obtain ⟨B, hB, hb⟩ := model_compact_bounds (fun o : Offset P => ((offset P o).n : ℤ)) hK hK0
    exact ⟨B, hB, fun _ _ _ _ o _ z hz _ => hb o z hz⟩
  · intro K hK hKU κ q hκ hq ε hε
    exact Eventually.of_forall (fun _ _ _ _ _ _ => by simp only [sub_self, norm_zero]; exact ⟨hε.le, hε.le⟩)
  · intro _ κ q hκ hq o parity
    simpa only [normalizer, zpow_natCast] using model_limit ((offset P o).n : ℤ)
  · intro K hK hKU ε hε
    filter_upwards [hsmall (ε / 4) (by positivity), eventually_ge_atTop start] with j hjS hj
    intro q hq k hk o z hz him
    have hzU := (hKU hz).1
    change ‖normalizedFrame P C D F j q k o z - model ((offset P o).n : ℤ) z‖ ≤ ε
    rw [hN j hj q hq k hk o z hzU him]
    have he := (modelShear_uniform_errors (offset P o).n
      (show 1 ≤ ‖z‖ by have h := hzU; change R < ‖z‖ at h; linarith) (s j q k o z) (t j q k o z)).1
    have hs := hjS q hq k hk o z hzU him
    linarith
  · intro K hK hKU ε hε
    filter_upwards [hsmall (ε / 4) (by positivity), eventually_ge_atTop start] with j hjS hj
    intro q hq k hk o z hz him
    have hzU := (hKU hz).1
    change ‖(normalizedFrame P C D F j q k o z)⁻¹ - (model ((offset P o).n : ℤ) z)⁻¹‖ ≤ ε
    rw [hN j hj q hq k hk o z hzU him]
    have he := (modelShear_uniform_errors (offset P o).n
      (show 1 ≤ ‖z‖ by have h := hzU; change R < ‖z‖ at h; linarith) (s j q k o z) (t j q k o z)).2
    have hs := hjS q hq k hk o z hzU him
    linarith

#print axioms local_of_scalar

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
