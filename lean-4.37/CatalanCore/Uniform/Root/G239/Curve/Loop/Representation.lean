module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.CompactSound
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FixedBoundsSound

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.Direct.Packed
open CatalanCore.Uniform.Decay.Machine.Fast.Packing

noncomputable def polynomialValue (bases : Powers) (p : Poly) (P : Polynomial GaussianInt) (z : ℂ) : ℂ :=
  P.eval₂ GaussianInt.toComplex z/((p.denominator.value bases:ℕ):ℂ)/z^p.pole

def Realizes (bases : Powers) (width : ℕ) (p : Poly) (f : ℂ → ℂ) : Prop :=
  ∃ P : Polynomial GaussianInt, Encodes width p P ∧ ∀ z : ℂ, ‖z‖=1 → f z=polynomialValue bases p P z

theorem Realizes.congr {bases : Powers} {width : ℕ} {p : Poly} {f g : ℂ → ℂ}
    (h : Realizes bases width p f) (he : ∀ z, ‖z‖=1 → g z=f z) : Realizes bases width p g := by
  obtain ⟨P,hP,hf⟩ := h
  exact ⟨P,hP,fun z hz => (he z hz).trans (hf z hz)⟩

theorem Realizes.norm_le_cap {bases : Powers} {width : ℕ} {p : Poly} {f : ℂ → ℂ}
    (h : Realizes bases width p f) (z : ℂ) (hz : ‖z‖=1) :
    ‖f z‖≤(p.cap:ℝ)/(p.denominator.value bases:ℝ) := by
  obtain ⟨P,hP,hf⟩ := h
  rw [hf z hz]
  have hd : P.natDegree<P.natDegree+1 := Nat.lt_succ_self _
  have he := gaussian_eval_mass_range P (P.natDegree+1) hd z hz.le
  rw [← polynomialMass_range P (P.natDegree+1) hd] at he
  have he' : ‖P.eval₂ GaussianInt.toComplex z‖≤(p.cap:ℝ) :=
    he.trans (by exact_mod_cast hP.mass_le)
  have hh := div_le_div_of_nonneg_right he'
    (by positivity : (0:ℝ)≤(p.denominator.value bases:ℝ))
  simpa [polynomialValue,norm_div,norm_pow,hz] using hh

theorem Realizes.eq_zero_of_cap {bases : Powers} {width : ℕ} {p : Poly} {f : ℂ → ℂ}
    (h : Realizes bases width p f) (hc : p.cap=0) (z : ℂ) (hz : ‖z‖=1) : f z=0 := by
  have hh := h.norm_le_cap z hz
  rw [hc,Nat.cast_zero,zero_div] at hh
  exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))

theorem realizes_constant (bases : Powers) (width : ℕ) (a : ℤ×ℤ) (den : Powers) :
    Realizes bases width (Poly.constant a den)
      (fun _ => GaussianInt.toComplex (⟨a.1,a.2⟩:GaussianInt)/((den.value bases:ℕ):ℂ)) := by
  refine ⟨C (⟨a.1,a.2⟩:GaussianInt),⟨?_,?_,?_⟩,?_⟩
  · simp [Poly.constant,encode]
  · simp [Poly.constant]
  · rw [polynomialMass_C]
    rfl
  · intro z hz
    simp [polynomialValue,Poly.constant]

theorem realizes_zero (bases : Powers) (width : ℕ) :
    Realizes bases width (Poly.constant (0,0)) (fun _ : ℂ => 0) := by
  simpa [Powers.value,GaussianInt.toComplex_def'] using realizes_constant bases width (0,0) ⟨0,0,0,0⟩

theorem realizes_input (bases : Powers) (width : ℕ) (p : Kernel.Poly) (den : Powers)
    (hw : 0<width) (hp : p.valid=true) :
    Realizes bases width (Poly.input width p den)
      (fun z => (kernelPolynomial p).eval₂ GaussianInt.toComplex z/((den.value bases:ℕ):ℂ)/z^p.pole) := by
  refine ⟨kernelPolynomial p,⟨?_,?_,?_⟩,?_⟩
  · exact kernelPolynomial_encode p hp width hw
  · have hh := kernelPolynomial_degree p hp
    have hc := (polyFacts_of_valid p hp).count_eq
    simpa [Poly.input,hc] using hh
  · exact kernelPolynomial_mass p hp
  · intro z hz
    rfl

theorem polynomialMass_neg (P : Polynomial GaussianInt) : polynomialMass (-P)=polynomialMass P := by
  classical
  simp [polynomialMass,gaussianMass]

theorem Realizes.neg {bases : Powers} {width : ℕ} {p : Poly} {f : ℂ → ℂ}
    (h : Realizes bases width p f) : Realizes bases width p.neg (fun z => -f z) := by
  obtain ⟨P,hP,hf⟩ := h
  refine ⟨-P,⟨?_,?_,?_⟩,?_⟩
  · change (-p.numerator.1,-p.numerator.2)=encode width (-P)
    rw [hP.numerator_eq]
    simp [Poly.neg,encode]
  · simpa [Poly.neg] using hP.degree_le
  · simpa [Poly.neg,polynomialMass_neg] using hP.mass_le
  · intro z hz
    change -f z=polynomialValue bases p.neg (-P) z
    rw [hf z hz]
    simp [polynomialValue,Poly.neg] <;> ring

#print axioms Realizes.norm_le_cap
#print axioms realizes_input
#print axioms Realizes.neg
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
