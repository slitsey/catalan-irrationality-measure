module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.ShortPolynomial
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Scalar
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Short
open SolveAux Lowner.Integrals Lowner.Numbers.Enclosures.Sheet
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

def scalarDisk {n : ℕ} (e : Scalar n) (lo hi : Fin n → ℚ) : Disk :=
  let I := (e.enclosure lo hi).value
  ⟨((I.lo+I.hi)/2,0),|I.hi-I.lo|/2⟩
theorem scalarDisk_contains {n : ℕ} (e : Scalar n) (lo hi : Fin n → ℚ)
    {x : Fin n → ℝ} (hx : InBox lo hi x) : (scalarDisk e lo hi).Contains (e.eval x : ℂ) := by
  have hs := (e.enclosure_contains lo hi hx).1
  let I := (e.enclosure lo hi).value
  change (I.lo : ℝ)≤e.eval x ∧ e.eval x≤(I.hi : ℝ) at hs
  have hord : (I.lo : ℝ)≤I.hi := hs.1.trans hs.2
  have hab : (|I.hi-I.lo| : ℚ)=I.hi-I.lo := abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr hord)
  change ‖(e.eval x : ℂ)-Coefficients.normalizer ((I.lo+I.hi)/2,0)‖≤(|I.hi-I.lo|/2 : ℚ)
  rw [hab]
  simp only [Coefficients.normalizer,Rat.cast_zero,zero_mul,add_zero]
  rw [←Complex.ofReal_ratCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  push_cast
  exact abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩

def diskAdd (p q : Disk) : Disk := ⟨add p.centre q.centre,p.radius+q.radius⟩
def diskNeg (p : Disk) : Disk := ⟨(-p.centre.1,-p.centre.2),p.radius⟩
def diskSub (p q : Disk) : Disk := diskAdd p (diskNeg q)
def diskI (p : Disk) : Disk := ⟨(-p.centre.2,p.centre.1),p.radius⟩
theorem diskAdd_contains (p q : Disk) (z w : ℂ) (hp : p.Contains z) (hq : q.Contains w) :
    (diskAdd p q).Contains (z+w) := by
  change ‖z+w-Coefficients.normalizer (add p.centre q.centre)‖≤((p.radius+q.radius : ℚ) : ℝ)
  rw [centre_add,Rat.cast_add]
  have he : z+w-(Coefficients.normalizer p.centre+Coefficients.normalizer q.centre)=
    (z-Coefficients.normalizer p.centre)+(w-Coefficients.normalizer q.centre) := by ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hp hq)
theorem diskNeg_contains (p : Disk) (z : ℂ) (hp : p.Contains z) : (diskNeg p).Contains (-z) := by
  have he : Coefficients.normalizer (-p.centre.1,-p.centre.2)= -Coefficients.normalizer p.centre := by
    simp [Coefficients.normalizer]
    <;> ring
  change ‖-z-Coefficients.normalizer (-p.centre.1,-p.centre.2)‖≤(p.radius : ℝ)
  rw [he]
  have hn : -z- -Coefficients.normalizer p.centre= -(z-Coefficients.normalizer p.centre) := by ring
  rw [hn,norm_neg]
  exact hp
theorem diskSub_contains (p q : Disk) (z w : ℂ) (hp : p.Contains z) (hq : q.Contains w) :
    (diskSub p q).Contains (z-w) := by
  simpa only [diskSub,sub_eq_add_neg] using diskAdd_contains p (diskNeg q) z (-w) hp (diskNeg_contains q w hq)
theorem diskI_contains (p : Disk) (z : ℂ) (hp : p.Contains z) : (diskI p).Contains (z*Complex.I) := by
  have he : Coefficients.normalizer (-p.centre.2,p.centre.1)=Coefficients.normalizer p.centre*Complex.I := by
    apply Complex.ext <;> simp [Coefficients.normalizer,Complex.mul_re,Complex.mul_im]
  change ‖z*Complex.I-Coefficients.normalizer (-p.centre.2,p.centre.1)‖≤(p.radius : ℝ)
  rw [he,←sub_mul,norm_mul,Complex.norm_I,mul_one]
  exact hp

def constant (c : ℚ×ℚ) : Polynomial := ⟨[c],0⟩
theorem constant_eval (c : ℚ×ℚ) (u : ℂ) : (constant c).eval u=Coefficients.normalizer c := by
  simp [constant,Polynomial.eval,horner]
def diskPayload (bits : ℕ) (p : Disk) : CoefficientData×ℚ := (constant p.centre).payload bits p.radius

theorem diskPayload_encloses {a h : ℚ} (bits : ℕ) (p : Disk) (z : ℂ) (hp : p.Contains z) :
    Ball.Encloses a h (factorPayloadBall (diskPayload bits p)) (fun _ => z) := by
  apply Polynomial.payload_encloses
  intro t ht u hu he
  simpa only [constant_eval,Disk.Contains] using hp

def affinePayload (bits : ℕ) (p : Polynomial) (c0 c1 : Disk) : CoefficientData×ℚ :=
  (p.affine c0.centre c1.centre).payload bits (c0.radius+p.mass*c1.radius)

theorem affinePayload_encloses {a h : ℚ} (bits : ℕ) (p : Polynomial) (c0 c1 : Disk)
    (z0 z1 : ℂ) (f : ℝ → ℂ)
    (h0 : c0.Contains z0) (h1 : c1.Contains z1) (hlen : p.pole<p.coefficients.length)
    (hf : ∀t∈Set.Icc (a : ℝ) ((a+h : ℚ) : ℝ),∀u : ℂ,‖u‖=1 →
      (t : ℂ)=(a : ℂ)+(h : ℂ)/2+(h : ℂ)*(u+u⁻¹)/4 → p.eval u=f t) :
    Ball.Encloses a h (factorPayloadBall (affinePayload bits p c0 c1)) (fun t => z0+z1*f t) := by
  apply Polynomial.payload_encloses
  intro t ht u hu he
  have hu0 : u≠0 := by intro hz; simpa [hz] using hu
  rw [Polynomial.affine_eval p _ _ u hlen hu0,←hf t ht u hu he]
  have hid : z0+z1*p.eval u-(Coefficients.normalizer c0.centre+Coefficients.normalizer c1.centre*p.eval u)=
      (z0-Coefficients.normalizer c0.centre)+(z1-Coefficients.normalizer c1.centre)*p.eval u := by ring
  rw [hid]
  have hm : ‖(z1-Coefficients.normalizer c1.centre)*p.eval u‖≤(c1.radius : ℝ)*(p.mass : ℝ) := by
    rw [norm_mul]
    exact mul_le_mul h1 (p.norm_le u hu) (norm_nonneg _) ((norm_nonneg _).trans h1)
  exact (norm_add_le _ _).trans (by simpa only [Rat.cast_add,Rat.cast_mul,mul_comm] using add_le_add h0 hm)

#print axioms scalarDisk_contains
#print axioms affinePayload_encloses
end CatalanCore.Uniform.Decay.Machine.Direct.Short
