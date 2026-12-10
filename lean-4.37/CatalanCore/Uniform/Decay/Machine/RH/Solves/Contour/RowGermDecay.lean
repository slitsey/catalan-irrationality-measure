module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RowGermFactors
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermDecay
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermBoundary
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.DiscAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RawNonzero
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def rowGermExponent {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) (z : ℂ) : ℝ :=
  (P.n0 : ℝ)*(X.lowerG 0 z-X.upperG 2 z).re+Real.log ‖rowGermProduct (Beta.nominal P 1) X.root z‖

theorem rowGermExponent_centre {P : Parameters} (hP : Admissible P) {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) : rowGermExponent X x = (P.n0 : ℝ)*C.rowPhase x := by
  have hx0 : x ≠ 0 := fun h => X.ordinary X.centre_mem (by simp [marked,h])
  have hx1 : x ≠ 1 := fun h => X.ordinary X.centre_mem (by simp [marked,h])
  have hz0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have hz1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx1
  have hn := Seams.normalized_row_norm hP C 1 hx0 hx1
  have hp := Seams.rowProduct_ne_zero (Beta.nominal P 1) hz0 hz1
  have hl := congrArg Real.log hn
  rw [norm_mul,Complex.norm_exp,Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hp),Real.log_exp,Real.log_exp] at hl
  unfold rowGermExponent
  rw [X.lower_value 0,X.upper_value 2,rowGermProduct_real _ X.root x X.root_value]
  simpa only [Nat.cast_one,mul_one,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hl

theorem BandDisc.rowGermExponent_continuousAt {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    {D : Lenses} {X : PrimitiveDisc C I x} (B : BandDisc X D) {z : ℂ} (hz : z ∈ ball (x : ℂ) B.radius) :
    ContinuousAt (rowGermExponent X) z := by
  have hzX := B.subset_primitives hz
  have hp := rowGermProduct_analytic_ne (Beta.nominal P 1) (fun h => B.regular.2.1 (h ▸ hz))
    (fun h => B.regular.2.2 (h ▸ hz)) (X.root_analytic z hzX) (B.root_sums z hz).1
  unfold rowGermExponent
  exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
    ((X.lower_analytic 0 z hzX).sub (X.upper_analytic 2 z hzX)).continuousAt)).add
      (hp.1.continuousAt.norm.log (norm_ne_zero_iff.mpr hp.2))

theorem BandDisc.row_germ_bound {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    {D : Lenses} {X : PrimitiveDisc C I x} (B : BandDisc X D) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ ball (x : ℂ) B.radius) (hneg : ∀ z ∈ K, rowGermExponent X z < 0) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ t : ℂ, ‖t‖ = 1 → ∀ right : Bool, ∀ o : Offset P, ∀ z ∈ K,
      ‖Complex.exp ((P.n0*j : ℝ)*(X.lowerG 0 z-X.upperG 2 z))*germRawRow (Beta.tuple P j o) t right X.root z‖ ≤ A*Real.exp (-c*j) := by
  let a : (Offset P × Bool) → ℂ → ℂ := fun i z =>
    -(Real.pi*Complex.I)*(if i.2 then (1 : ℂ)/2 else 1)/X.root z*rowGermProduct (offset P i.1) X.root z
  have hz0 (z : ℂ) (hz : z ∈ K) : z ≠ 0 := fun h => B.regular.2.1 (h ▸ hKU hz)
  have hz1 (z : ℂ) (hz : z ∈ K) : z ≠ 1 := fun h => B.regular.2.2 (h ▸ hKU hz)
  have hp (p : Beta.Tuple) (z : ℂ) (hz : z ∈ K) := rowGermProduct_analytic_ne p (hz0 z hz) (hz1 z hz)
    (X.root_analytic z (B.subset_primitives (hKU hz))) (B.root_sums z (hKU hz)).1
  obtain ⟨c,hc,A,hA,hbound⟩ := compact_exp_power_bound hK (P.n0 : ℝ)
    (fun z => X.lowerG 0 z-X.upperG 2 z) (rowGermProduct (Beta.nominal P 1) X.root) a
    (fun z hz => ((X.lower_analytic 0 z (B.subset_primitives (hKU hz))).sub
      (X.upper_analytic 2 z (B.subset_primitives (hKU hz)))).continuousAt.continuousWithinAt)
    (fun z hz => (hp (Beta.nominal P 1) z hz).1.continuousAt.continuousWithinAt)
    (fun z hz => (hp (Beta.nominal P 1) z hz).2)
    (fun i z hz => ((analyticAt_const.div (X.root_analytic z (B.subset_primitives (hKU hz)))
      (X.root_ne z (B.subset_primitives (hKU hz)))).mul (hp (offset P i.1) z hz).1).continuousAt.continuousWithinAt) hneg
  refine ⟨c,hc,A,hA,?_⟩
  intro j t ht right o z hz
  rw [germRawRow_norm_unit _ t ht right X.root z]
  have he : Complex.exp ((P.n0*j : ℝ)*(X.lowerG 0 z-X.upperG 2 z))*germRawRow (Beta.tuple P j o) 1 right X.root z =
      Complex.exp ((P.n0*j : ℝ)*(X.lowerG 0 z-X.upperG 2 z))*rowGermProduct (Beta.nominal P 1) X.root z^j*a (o,right) z := by
    rw [germRawRow_product,rowGermProduct_tuple P j o X.root (hz0 z hz) (hz1 z hz) (B.root_sums z (hKU hz)).1,rowGermProduct_nominal]
    dsimp only [a]
    ring
  rw [he]
  exact hbound j (o,right) z hz

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
