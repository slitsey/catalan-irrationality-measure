module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.CubicAnalytic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology

 theorem analytic_power_coordinate {W : ℂ → ℂ} {c : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hW : AnalyticAt ℂ W c) (hord : analyticOrderAt W c=n) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ c ∧ φ c=0 ∧ deriv φ c ≠ 0 ∧
      ∀ᶠ z in 𝓝 c, W z=(φ z)^n := by
  obtain ⟨g,hg,hg0,hfg⟩ := hW.analyticOrderAt_eq_natCast.mp hord
  let a : ℂ := (g c)^((n:ℂ)⁻¹)
  have han : a^n=g c := Complex.cpow_nat_inv_pow _ hn
  have ha0 : a ≠ 0 := by intro he; rw [he,zero_pow hn] at han; exact hg0 han.symm
  let u : ℂ → ℂ := fun z => (g z/g c)^((n:ℂ)⁻¹)
  have hu0 : u c=1 := by simp [u,hg0]
  have hu : AnalyticAt ℂ u c := by
    apply (hg.div analyticAt_const hg0).cpow analyticAt_const
    simp [hg0]
  let φ : ℂ → ℂ := fun z => (z-c)*a*u z
  have hφ : AnalyticAt ℂ φ c :=
    ((analyticAt_id.fun_sub analyticAt_const).fun_mul analyticAt_const).fun_mul hu
  have hd : HasDerivAt φ a c := by
    simpa only [φ,Pi.mul_apply,id_eq,sub_self,one_mul,zero_mul,zero_add,add_zero,hu0,mul_one] using
      ((((hasDerivAt_id c).sub_const c).mul_const a).fun_mul hu.differentiableAt.hasDerivAt)
  refine ⟨φ,hφ,by simp [φ],by rw [hd.deriv]; exact ha0,?_⟩
  filter_upwards [hfg] with z hz
  change W z=((z-c)*a*u z)^n
  rw [hz]
  simp only [smul_eq_mul,mul_pow,han]
  have hun : u z^n=g z/g c := Complex.cpow_nat_inv_pow _ hn
  rw [hun]
  field_simp

 theorem root_constant {D : Set ℝ} {f : ℝ → ℂ} {a : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hD : IsPreconnected D) (hf : ContinuousOn f D) (hp : ∀ x ∈ D, f x^n=a) :
    (f '' D).Subsingleton := by
  have hpoly : (Polynomial.X^n-Polynomial.C a : Polynomial ℂ) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) a
  have hfinite : (f '' D).Finite := by
    apply (Polynomial.finite_setOf_isRoot hpoly).subset
    rintro _ ⟨x,hx,rfl⟩
    simpa [Polynomial.IsRoot] using sub_eq_zero.mpr (hp x hx)
  exact (hD.image f hf).isDiscrete_iff_subsingleton.mp hfinite.isDiscrete

 theorem analytic_root_factor {H : ℂ → ℂ} {n : ℕ} (hn : n ≠ 0)
    (hH : AnalyticAt ℂ H 0) (hH0 : H 0 ≠ 0) :
    ∃ k : ℂ → ℂ, AnalyticAt ℂ k 0 ∧ k 0 ≠ 0 ∧ ∀ z, (k z)^n=H z := by
  let a := (H 0)^((n:ℂ)⁻¹)
  have han : a^n=H 0 := Complex.cpow_nat_inv_pow _ hn
  have ha0 : a ≠ 0 := by intro he; rw [he,zero_pow hn] at han; exact hH0 han.symm
  let u : ℂ → ℂ := fun z => (H z/H 0)^((n:ℂ)⁻¹)
  have hu : AnalyticAt ℂ u 0 := by
    apply (hH.div analyticAt_const hH0).cpow analyticAt_const
    simp [hH0]
  have hu0 : u 0=1 := by simp [u,hH0]
  refine ⟨fun z => a*u z,analyticAt_const.fun_mul hu,by simpa only [hu0,mul_one] using ha0,?_⟩
  intro z
  rw [mul_pow,han]
  have hun : u z^n=H z/H 0 := Complex.cpow_nat_inv_pow _ hn
  rw [hun]
  exact mul_div_cancel₀ _ hH0

#print axioms analytic_power_coordinate
#print axioms analytic_root_factor
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
