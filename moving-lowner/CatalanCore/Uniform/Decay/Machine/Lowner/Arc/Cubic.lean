module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc

open Filter Topology

/-- A cubic zero is the cube of a local holomorphic coordinate. -/
theorem cubic_coordinate {W : ℂ → ℂ} {c : ℂ} (hW : AnalyticAt ℂ W c)
    (hord : analyticOrderAt W c = 3) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, c ∈ e.source ∧ e c = 0 ∧
      ∀ᶠ z in 𝓝 c, W z = (e z) ^ 3 := by
  classical
  obtain ⟨g, hg, hg0, hfg⟩ := hW.analyticOrderAt_eq_natCast.mp hord
  let a : ℂ := (g c) ^ ((3 : ℂ)⁻¹)
  have ha3 : a ^ 3 = g c := Complex.cpow_nat_inv_pow _ (by norm_num : (3 : ℕ) ≠ 0)
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at ha3
    exact hg0 ha3.symm
  let u : ℂ → ℂ := fun z => (g z / g c) ^ ((3 : ℂ)⁻¹)
  have hu0 : u c = 1 := by simp [u, hg0]
  have hu : AnalyticAt ℂ u c := by
    apply (hg.div analyticAt_const hg0).cpow analyticAt_const
    simp [hg0]
  let φ : ℂ → ℂ := fun z => (z - c) * a * u z
  have hφ : AnalyticAt ℂ φ c :=
    ((analyticAt_id.sub analyticAt_const).mul analyticAt_const).mul hu
  have hφ0 : φ c = 0 := by simp [φ]
  have hd : HasDerivAt φ a c := by
    simpa only [φ, Pi.mul_apply, id_eq, sub_self, one_mul, zero_mul, zero_add, add_zero, hu0, mul_one] using
      ((((hasDerivAt_id c).sub_const c).mul_const a).fun_mul hu.hasStrictDerivAt.hasDerivAt)
  have hs : HasStrictDerivAt φ a c := by
    simpa only [hd.deriv] using hφ.hasStrictDerivAt
  let hf := hs.hasStrictFDerivAt_equiv ha0
  let e := hf.toOpenPartialHomeomorph φ
  refine ⟨e, hf.mem_toOpenPartialHomeomorph_source, hφ0, ?_⟩
  filter_upwards [hfg] with z hz
  change W z = ((z - c) * a * u z) ^ 3
  rw [hz]
  simp only [smul_eq_mul, mul_pow, ha3]
  have hu3 : u z ^ 3 = g z / g c :=
    Complex.cpow_nat_inv_pow _ (by norm_num : (3 : ℕ) ≠ 0)
  rw [hu3]
  field_simp

#print axioms cubic_coordinate

end CatalanCore.Uniform.Decay.Machine.Lowner.Arc




