module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedFormulaContent
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityWF
public import CatalanCore.Uniform.Content.Generic.UR.PointForm

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Set MeasureTheory Finset
open scoped Topology

/-- CT00a. -/
structure ContentLaw (Design : Type) (Covers : Design → Prop) where
  /-- HOL's compile of the design into its point form (a reused HOL Lean part). -/
  compile : Design → PointForm
  /-- Normalisation contract (v2.1 §3): content per n² of the compiled determinant at size
  `scale d k`, with the type's rank or size units and stride. The match is proved by each type's
  compile-to-family theorem, which supplies the polynomial family and its coefficient scores.
  CS12 (`content_to_m01`) consumes that theorem; it is not the proof of the match. -/
  scale : Design → ℕ → ℕ
  scale_tendsto : ∀ d, Covers d → Tendsto (scale d) atTop atTop
  /-- v_p of the compiled determinant at size n. -/
  valuation : Design → ℕ → ℕ → WithTop ℤ
  /-- The paper law's bulk range (with primality, its only hypothesis besides `Covers`). -/
  bulk : Design → ℕ → ℕ → Prop

section

variable (tailEmit : GExpr → ℚ → Option (ℚ × ℚ × List RootTailTerm))

/-- CT00. A construction type: the Theorem B package of v2.1 for its content law. Every proof field
ranges over all covered designs of the record. Λ is not a field. Determinant normalisation (per n²). -/
structure ConstructionType {Design : Type} {Covers : Design → Prop} (L : ContentLaw Design Covers) where
  conductor : Design → ℕ
  conductor_pos : ∀ d, 0 < conductor d
  window : Design → ℚ
  window_pos : ∀ d, 0 < window d
  special : Design → Finset ℕ
  /-- A computable enumeration of the special primes, for the root's `ClosedExpr`
  (`Finset.toList` is noncomputable; `Finset.sort` uses well-founded merge sort). -/
  specialList : Design → List ℕ
  specialList_nodup : ∀ d, (specialList d).Nodup
  specialList_toFinset : ∀ d, (specialList d).toFinset = special d
  special_prime : ∀ d, ∀ p ∈ special d, p.Prime
  conductor_special : ∀ d, ∀ p, p.Prime → p ∣ conductor d → p ∈ special d
  /-- The template: the paper law's lower bound written as a GExpr, compiled from the design's point
  form, one per residue `u < conductor`. -/
  template : PointForm → ℕ → GExpr
  template_wf : ∀ d, Covers d → ∀ u < conductor d, Nat.Coprime u (conductor d) →
    (template (L.compile d) u).WFCore (window d)
  /-- Package (i)–(ii): below the valuation on bulk primes outside a sparse bad set. -/
  bad : Design → ℕ → Finset ℕ
  bad_mass : ∀ d, Covers d → ∃ K : ℝ, ∀ n,
    ∑ p ∈ bad d n, Real.log (p : ℝ) ≤ K * Real.log ((n : ℝ) + 1)
  bulkL : Design → ℝ
  bulkL_pos : ∀ d, 0 < bulkL d
  bulk_cover : ∀ d, Covers d → ∀ k p, p.Prime → p ∉ special d → p ∉ bad d (L.scale d k) →
    bulkL d * (L.scale d k : ℝ) < (p : ℝ) ^ 2 → (p : ℝ) ≤ (L.scale d k : ℝ) * (window d : ℝ) →
      L.bulk d (L.scale d k) p
  /-- Package (i): the paper content law, applied once for the type, directly to the valuation. -/
  template_le_valuation : ∀ d, Covers d → ∀ k p, p.Prime → L.bulk d (L.scale d k) p →
    p ∉ special d → p ∉ bad d (L.scale d k) →
      ((template (L.compile d) (p % conductor d)).disc (L.scale d k) p : EReal) ≤
        valE (intValQ (L.valuation d (L.scale d k) p))
  tail_ok : ∀ d, Covers d → ∀ u < conductor d, Nat.Coprime u (conductor d) →
    tailEmit (template (L.compile d) u) (window d) ≠ none
  /-- Package (iv), exterior. -/
  exterior : ∀ d, Covers d → ∀ k (p : ℕ), p.Prime → (L.scale d k : ℝ) * (window d : ℝ) < p →
    (0 : WithTop ℤ) ≤ L.valuation d (L.scale d k) p
  /-- Package (iii): small and bad primes (C04). -/
  exceptional : ∀ d, Covers d →
    GuardedFormulaExceptional (L.scale d) (window d) (special d) (L.valuation d)
  /-- Package (iv): special primes with proved rates. -/
  specialScore : Design → ℕ → ℕ → ℝ
  /-- Rational rates, so that the root's value is one `ClosedExpr` (v2.1 §4: one kernel check). -/
  specialRate : Design → ℕ → ℚ
  specialRate_tendsto : ∀ d, Covers d → ∀ p ∈ special d,
    Tendsto (fun n : ℕ => specialScore d n p / (n : ℝ) ^ 2) atTop (𝓝 ((specialRate d p : ℚ) : ℝ))
  special_below : ∀ d, Covers d → ∀ k p, p ∈ special d →
    (p : ℝ) ≤ (L.scale d k : ℝ) * (window d : ℝ) →
      (specialScore d (L.scale d k) p : EReal) ≤ valE (intValQ (L.valuation d (L.scale d k) p))

end

section

variable {tailEmit : GExpr → ℚ → Option (ℚ × ℚ × List RootTailTerm)}
variable (classIntegrate : ℕ → (ℕ → GExpr) → ℚ → Option ClosedExpr)

/-- CT03. The only speed-up: a fast integrator proved equal on the whole guard domain. -/
structure ConstructionType.FastEval {Design : Type} {Covers : Design → Prop}
    {L : ContentLaw Design Covers} (T : ConstructionType tailEmit L) where
  run : Design → Option ClosedExpr
  run_eq : ∀ d, Covers d → run d = classIntegrate (T.conductor d) (T.template (L.compile d)) (T.window d)

end

end CatalanCore.Uniform.Content.Generic.UR
