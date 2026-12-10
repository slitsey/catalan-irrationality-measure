module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanks.RealExtremal
public import CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanks.ComplexMonic
public import CatalanCore.Uniform.Root.G239.Curve.PhysicalCommonRoot

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanksProof
open CatalanMeasure.Parametric
open CatalanCore.Uniform.Root.G239.Curve AlgebraicData

noncomputable def rankQ {P : Parameters} (d : AlgebraicData P) (x : ℝ) : ℝ :=
  let b := monicB P x
  let c := d.monicC x
  let D := quarticSturmD b c (d.monicD x) (d.monicE x)
  let E := quarticSturmE b c (d.monicD x) (d.monicE x)
  6*E^2-3*b*E*D+c*D^2

noncomputable def rankS {P : Parameters} (d : AlgebraicData P) (x σ : ℝ) : ℝ :=
  let b := monicB P x
  let c := d.monicC x
  let D := quarticSturmD b c (d.monicD x) (d.monicE x)
  let E := quarticSturmE b c (d.monicD x) (d.monicE x)
  σ*D*(b*D-4*E)

 theorem branch_extremal (t : NodeParameter) (i : Fin 6) (σ : ℝ) (hσ : σ^2=1)
    (hq : 0<rankQ (familyData t) (branchRoot t i))
    (hs : 0<rankS (familyData t) (branchRoot t i) σ) :
    ∃ y : ℝ, (familyData t).G y (branchRoot t i)=0 ∧
      (familyData t).Gy y (branchRoot t i)=0 ∧
      ∀ r : ℝ, (familyData t).G r (branchRoot t i)=0 → σ*(r-y)≤0 := by
  let d := familyData t
  let x := branchRoot t i
  have h0 : x≠0 := (branchRoot_nopole t i).1
  have h1 : x≠1 := (branchRoot_nopole t i).2
  have hm : x≠-1 := branchRoot_ne_minus_one t i
  have hc0 : (x:ℂ)≠0 := by exact_mod_cast h0
  have hc1 : (x:ℂ)≠1 := by exact_mod_cast h1
  have hcm : (x:ℂ)≠-1 := by exact_mod_cast hm
  have hlead : x^3*(x-1)^3*(x+1)≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h0) (pow_ne_zero 3 (sub_ne_zero.mpr h1)))
      (by intro h; apply hm; linarith)
  have hleadC : ((x^3*(x-1)^3*(x+1):ℝ):ℂ)≠0 := by exact_mod_cast hlead
  obtain ⟨z,hz,hdz⟩ := (d.branchPolynomial_zero_iff_branch x hc0 hc1 hcm).mp (branchRoot_zero t i)
  have hpz : z^4+(monicB CatalanCore.GNV.g239 x:ℂ)*z^3+(d.monicC x:ℂ)*z^2+
      (d.monicD x:ℂ)*z+(d.monicE x:ℂ)=0 := by
    have he := physical_monic_complex_eval d x z h0 h1 hm
    rw [hz] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hleadC
  have hpdz : 4*z^3+3*(monicB CatalanCore.GNV.g239 x:ℂ)*z^2+
      2*(d.monicC x:ℂ)*z+(d.monicD x:ℂ)=0 := by
    have he := physical_monic_complex_derivative d x z h0 h1 hm
    rw [hdz] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hleadC
  obtain ⟨y,hy,hdy,hrank⟩ := quartic_exists_extremal_double
    (monicB CatalanCore.GNV.g239 x) (d.monicC x) (d.monicD x) (d.monicE x) σ hσ
    ⟨z,hpz,hpdz⟩ hq hs
  refine ⟨y,?_,?_,?_⟩
  · rw [physical_monic_complex_eval d x y h0 h1 hm]
    have hyC : (y:ℂ)^4+(monicB CatalanCore.GNV.g239 x:ℂ)*(y:ℂ)^3+
        (d.monicC x:ℂ)*(y:ℂ)^2+(d.monicD x:ℂ)*(y:ℂ)+(d.monicE x:ℂ)=0 := by exact_mod_cast hy
    rw [hyC,mul_zero]
  · rw [physical_monic_complex_derivative d x y h0 h1 hm]
    have hyC : 4*(y:ℂ)^3+3*(monicB CatalanCore.GNV.g239 x:ℂ)*(y:ℂ)^2+
        2*(d.monicC x:ℂ)*(y:ℂ)+(d.monicD x:ℂ)=0 := by exact_mod_cast hdy
    rw [hyC,mul_zero]
  · intro r hr
    have hpr := (physical_monic_zero_iff d x r h0 h1 hm).mp hr
    apply hrank r
    simpa [monicPolynomial] using hpr

#print axioms branch_extremal
end CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanksProof
