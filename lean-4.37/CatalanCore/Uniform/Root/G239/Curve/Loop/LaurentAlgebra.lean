module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.LaurentSound

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Laurent

/-- Integer powers retain the support shift when polynomial products are packed. -/
theorem laurentValue_multiply (l m : ℤ) (p q : Coefficients) {z : ℂ} (hz : z≠0) :
    laurentValue (l+m) (multiply p q) z=laurentValue l p z*laurentValue m q z := by
  rw [laurentValue,laurentValue,laurentValue,value_multiply,zpow_add₀ hz]
  ring

theorem laurentValue_of_product {k : ℤ} {p q result : Coefficients}
    (h : productCheck p q result=true) (l m : ℤ) {z : ℂ} (hz : z≠0) :
    laurentValue (l+m) result z=laurentValue l p z*laurentValue m q z := by
  rw [laurentValue,laurentValue,laurentValue,productCheck_sound h,zpow_add₀ hz]
  ring

/-- Every point of the real interval is the symmetric coordinate of a unit complex number. -/
theorem exists_unit_symmetric_coordinate {x : ℝ} (hx : x∈Set.Icc (-1:ℝ) 1) :
    ∃ z : ℂ, ‖z‖=1 ∧ (z+z⁻¹)/2=(x:ℂ) := by
  rcases hx with ⟨hx0,hx1⟩
  let z : ℂ := ⟨x,Real.sqrt (1-x^2)⟩
  have hn : 0≤1-x^2 := by nlinarith [mul_nonneg (by linarith : 0≤1-x) (by linarith : 0≤1+x)]
  have hs : ‖z‖^2=1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp [z]
    nlinarith [Real.sq_sqrt hn]
  have hz : ‖z‖=1 := by nlinarith [norm_nonneg z]
  refine ⟨z,hz,?_⟩
  have he : z+z⁻¹=(2:ℂ)*(x:ℂ) := by
    rw [Complex.inv_eq_conj hz]
    apply Complex.ext <;> simp [z] <;> ring
  rw [he]
  ring

/-- Unit-circle Laurent mass bounds give a bound on the entire real interval. -/
theorem norm_real_interval_le_of_laurent (f : ℝ → ℂ) (lower : ℤ) (p : Coefficients)
    (hrep : ∀ z : ℂ, ‖z‖=1 → f (((z+z⁻¹)/2).re)=laurentValue lower p z) :
    ∀ x∈Set.Icc (-1:ℝ) 1, ‖f x‖≤(mass p:ℝ) := by
  intro x hx
  obtain ⟨z,hz,hcoord⟩ := exists_unit_symmetric_coordinate hx
  have hc : ((z+z⁻¹)/2).re=x := by rw [hcoord]; rfl
  rw [← hc,hrep z hz]
  exact norm_laurentValue_le_mass lower p hz

#print axioms exists_unit_symmetric_coordinate
#print axioms norm_real_interval_le_of_laurent
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Laurent
