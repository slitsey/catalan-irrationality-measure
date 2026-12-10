module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Compact
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScaleSound
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Bounds

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.Direct.Packed
open CatalanCore.Uniform.Decay.Machine.Fast.Packing

structure Encodes (w : ℕ) (p : Poly) (P : Polynomial GaussianInt) : Prop where
  numerator_eq : p.numerator=encode w P
  degree_le : P.natDegree≤2*p.pole
  mass_le : polynomialMass P≤p.cap

/-- The direct packed mass check bounds the represented function on the entire unit circle. -/
theorem Poly.boundCheck_sound (bases : Powers) (w depth : ℕ) (p : Poly)
    (num den : ℕ) (P : Polynomial GaussianInt)
    (henc : Encodes w p P) (hD : 0<p.denominator.value bases)
    (h : p.boundCheck bases w depth num den=true) (z : ℂ) (hz : ‖z‖=1) :
    ‖P.eval₂ GaussianInt.toComplex z/((p.denominator.value bases:ℕ):ℂ)/z^p.pole‖ ≤
      (num:ℝ)/(den:ℝ) := by
  have hc : 0<den ∧ 2<w ∧ 2*p.pole<2^depth ∧ p.cap<2^(w-2) ∧
      Kernel.signedMass w depth p.numerator*den≤num*p.denominator.value bases :=
    of_decide_eq_true h
  obtain ⟨hd,hw,hdeg,hcap,hbound⟩ := hc
  have hpdeg : P.natDegree<2^depth := henc.degree_le.trans_lt hdeg
  have hpcap : polynomialMass P<2^(w-1) :=
    henc.mass_le.trans_lt (hcap.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have hread := kernel_mass_polynomial w depth (by omega) P hpdeg hpcap
  rw [← henc.numerator_eq] at hread
  rw [hread] at hbound
  have heval := gaussian_eval_mass_range P (2^depth) hpdeg z hz.le
  rw [← polynomialMass_range P (2^depth) hpdeg] at heval
  have hnorm : ‖P.eval₂ GaussianInt.toComplex z/((p.denominator.value bases:ℕ):ℂ)/z^p.pole‖ ≤
      (polynomialMass P:ℝ)/(p.denominator.value bases:ℝ) := by
    have hh := div_le_div_of_nonneg_right heval (by positivity : (0:ℝ)≤(p.denominator.value bases:ℝ))
    simpa [norm_div,norm_pow,hz] using hh
  apply hnorm.trans
  apply (div_le_div_iff₀ (by exact_mod_cast hD) (by exact_mod_cast hd)).2
  exact_mod_cast hbound

#print axioms Poly.boundCheck_sound
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
