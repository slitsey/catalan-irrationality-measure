module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Cubic
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Algebra.Polynomial.Roots
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology

/-- The cubic coordinate with its analytic and nonzero-derivative data retained. -/
 theorem cubic_analytic_coordinate {W : ℂ → ℂ} {c : ℂ} (hW : AnalyticAt ℂ W c)
    (hord : analyticOrderAt W c=3) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ c ∧ φ c=0 ∧ deriv φ c ≠ 0 ∧
      ∀ᶠ z in 𝓝 c, W z=(φ z)^3 := by
  obtain ⟨g,hg,hg0,hfg⟩ := hW.analyticOrderAt_eq_natCast.mp hord
  let a : ℂ := (g c)^((3:ℂ)⁻¹)
  have ha3 : a^3=g c := Complex.cpow_nat_inv_pow _ (by norm_num : (3:ℕ)≠0)
  have ha0 : a ≠ 0 := by intro he; rw [he,zero_pow (by omega)] at ha3; exact hg0 ha3.symm
  let u : ℂ → ℂ := fun z => (g z/g c)^((3:ℂ)⁻¹)
  have hu0 : u c=1 := by simp [u,hg0]
  have hu : AnalyticAt ℂ u c := by
    apply (hg.div analyticAt_const hg0).cpow analyticAt_const
    simp [hg0]
  let φ : ℂ → ℂ := fun z => (z-c)*a*u z
  have hφ : AnalyticAt ℂ φ c :=
    ((analyticAt_id.sub analyticAt_const).mul analyticAt_const).mul hu
  have hd : HasDerivAt φ a c := by
    simpa only [φ,Pi.mul_apply,id_eq,sub_self,one_mul,zero_mul,zero_add,add_zero,hu0,mul_one] using
      ((((hasDerivAt_id c).sub_const c).mul_const a).fun_mul hu.hasStrictDerivAt.hasDerivAt)
  refine ⟨φ,hφ,by simp [φ],by rw [hd.deriv]; exact ha0,?_⟩
  filter_upwards [hfg] with z hz
  change W z=((z-c)*a*u z)^3
  rw [hz]
  simp only [smul_eq_mul,mul_pow,ha3]
  have hu3 : u z^3=g z/g c := Complex.cpow_nat_inv_pow _ (by norm_num : (3:ℕ)≠0)
  rw [hu3]
  field_simp

 theorem cube_root_constant {D : Set ℝ} {f : ℝ → ℂ} {a : ℂ}
    (hD : IsPreconnected D) (hf : ContinuousOn f D) (hp : ∀ x ∈ D, f x^3=a) :
    (f '' D).Subsingleton := by
  have hpoly : (Polynomial.X^3-Polynomial.C a : Polynomial ℂ) ≠ 0 := by
    intro h
    have hh := congrArg (fun p : Polynomial ℂ => p.coeff 3) h
    norm_num at hh
  have hfinite : (f '' D).Finite := by
    apply (Polynomial.finite_setOf_isRoot hpoly).subset
    rintro _ ⟨x,hx,rfl⟩
    simpa [Polynomial.IsRoot] using sub_eq_zero.mpr (hp x hx)
  exact (hD.image f hf).isDiscrete_iff_subsingleton.mp hfinite.isDiscrete

#print axioms cubic_analytic_coordinate
#print axioms cube_root_constant
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc
