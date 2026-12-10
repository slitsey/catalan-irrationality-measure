module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermDecay
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.DiscAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RawNorms
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def firstGermExponent {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) (z : ℂ) : ℝ :=
  (P.n0 : ℝ)*(X.upperG 1 z-X.upperG 0 z).re+Real.log ‖(z+X.root z)^(2*(Beta.nominal P 1).g)‖

theorem firstGermPower_tuple (P : Parameters) (j : ℕ) (o : Offset P) {q : ℂ} (hq : q ≠ 0) :
    q^(2*(Beta.tuple P j o).g) = (q^(2*(Beta.nominal P 1).g))^j*q^(2*(offset P o).g) := by
  rw [StepsProof.tuple_add_offset]
  have hg : (Beta.nominal P j).g = (Beta.nominal P 1).g*(j : ℤ) := by simp [Beta.nominal,Parameters.g]
  simp only [StepsProof.addTuple,mul_add,zpow_add₀ hq,hg]
  rw [← mul_assoc,zpow_mul,zpow_natCast]
  rfl

theorem BandDisc.firstGermExponent_continuousAt {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    {D : Lenses} {X : PrimitiveDisc C I x} (B : BandDisc X D) {z : ℂ} (hz : z ∈ ball (x : ℂ) B.radius) :
    ContinuousAt (firstGermExponent X) z := by
  have hzX := B.subset_primitives hz
  have hp : AnalyticAt ℂ (fun z => (z+X.root z)^(2*(Beta.nominal P 1).g)) z :=
    (analyticAt_id.add (X.root_analytic z hzX)).zpow (B.root_sums z hz).1
  unfold firstGermExponent
  exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
    ((X.upper_analytic 1 z hzX).sub (X.upper_analytic 0 z hzX)).continuousAt)).add
      (hp.continuousAt.norm.log (norm_ne_zero_iff.mpr (zpow_ne_zero _ (B.root_sums z hz).1)))

theorem firstGermExponent_centre {P : Parameters} (hP : Admissible P) {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) : firstGermExponent X x = (P.n0 : ℝ)*C.lensPhase x := by
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hP.1)
  unfold firstGermExponent
  rw [X.upper_value 1,X.upper_value 0,X.root_value]
  change (P.n0 : ℝ)*(C.g 1 x-C.g 0 x).re+Real.log ‖Beta.z₂ x^(2*(Beta.nominal P 1).g)‖ = _
  rw [Seams.norm_zpow_exp (Beta.z₂_ne_zero x),Real.log_exp]
  simp only [Curve.lensPhase,Beta.nominal,Parameters.g,Complex.sub_re,Complex.star_def,Complex.conj_re]
  push_cast
  field_simp [hn] <;> ring

theorem suppressed_exp_norm (n d : ℝ) (hn : n ≠ 0) (j : ℕ) (u : ℂ) :
    ‖Complex.exp (((n*j : ℝ) : ℂ)*(u-(d/n : ℝ)))‖ = Real.exp (-d*j)*‖Complex.exp (((n*j : ℝ) : ℂ)*u)‖ := by
  rw [Complex.norm_exp,Complex.norm_exp,← Real.exp_add]
  congr 1
  simp only [Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  field_simp [hn] <;> ring

theorem BandDisc.first_germ_bound {P : Parameters} (hP : Admissible P) {C : Curve P} {I : Fin 9} {x : ℝ}
    {D : Lenses} {X : PrimitiveDisc C I x} (B : BandDisc X D) (d : ℝ)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ ball (x : ℂ) B.radius)
    (hneg : ∀ z ∈ K, firstGermExponent X z-d < 0) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ o : Offset P, ∀ z ∈ K,
      Real.exp (-d*j)*‖Complex.exp ((P.n0*j : ℝ)*(X.upperG 1 z-X.upperG 0 z))*(z+X.root z)^(2*(Beta.tuple P j o).g)‖ ≤ A*Real.exp (-c*j) := by
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hP.1)
  let u : ℂ → ℂ := fun z => X.upperG 1 z-X.upperG 0 z-(d/(P.n0 : ℝ) : ℝ)
  let r : ℂ → ℂ := fun z => (z+X.root z)^(2*(Beta.nominal P 1).g)
  let a : Offset P → ℂ → ℂ := fun o z => (z+X.root z)^(2*(offset P o).g)
  have hneg' : ∀ z ∈ K, (P.n0 : ℝ)*(u z).re+Real.log ‖r z‖ < 0 := by
    intro z hz
    have he : (P.n0 : ℝ)*(u z).re+Real.log ‖r z‖ = firstGermExponent X z-d := by
      dsimp only [u,r,firstGermExponent]
      simp only [Complex.sub_re,Complex.ofReal_re]
      field_simp [hn]
      ring
    rw [he]
    exact hneg z hz
  obtain ⟨c,hc,A,hA,hbound⟩ := compact_exp_power_bound hK (P.n0 : ℝ) u r a
    (fun z hz => (((X.upper_analytic 1 z (B.subset_primitives (hKU hz))).sub
      (X.upper_analytic 0 z (B.subset_primitives (hKU hz)))).sub analyticAt_const).continuousAt.continuousWithinAt)
    (fun z hz => ((analyticAt_id.add (X.root_analytic z (B.subset_primitives (hKU hz)))).zpow (B.root_sums z (hKU hz)).1).continuousAt.continuousWithinAt)
    (fun z hz => zpow_ne_zero _ (B.root_sums z (hKU hz)).1)
    (fun o z hz => ((analyticAt_id.add (X.root_analytic z (B.subset_primitives (hKU hz)))).zpow (B.root_sums z (hKU hz)).1).continuousAt.continuousWithinAt) hneg'
  refine ⟨c,hc,A,hA,?_⟩
  intro j o z hz
  have hb := hbound j o z hz
  dsimp only [u,r,a] at hb
  rw [norm_mul,norm_mul,suppressed_exp_norm _ d hn j] at hb
  rw [firstGermPower_tuple P j o (B.root_sums z (hKU hz)).1,norm_mul,norm_mul]
  convert hb using 1 <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

