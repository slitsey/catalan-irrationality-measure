module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FactorPayload
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.SheetDisk
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Short
open Fast.Packing Lowner.Integrals Lowner.Numbers.Enclosures.Sheet
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

def add (p q : ℚ×ℚ) : ℚ×ℚ := (p.1+q.1,p.2+q.2)
def sub (p q : ℚ×ℚ) : ℚ×ℚ := (p.1-q.1,p.2-q.2)
theorem centre_add (p q : ℚ×ℚ) : Coefficients.normalizer (add p q)=Coefficients.normalizer p+Coefficients.normalizer q := by
  apply Complex.ext <;> simp [add,Coefficients.normalizer]
theorem centre_sub (p q : ℚ×ℚ) : Coefficients.normalizer (sub p q)=Coefficients.normalizer p-Coefficients.normalizer q := by
  apply Complex.ext <;> simp [sub,Coefficients.normalizer]

noncomputable def horner : List (ℚ×ℚ) → ℂ → ℂ
  | [],_ => 0
  | q::qs,u => Coefficients.normalizer q+u*horner qs u

def coefficient (bits : ℕ) (q : ℚ×ℚ) : ℤ×ℤ :=
  ((q.1*(2^bits : ℚ)).floor,(q.2*(2^bits : ℚ)).floor)
def rounded (bits : ℕ) (q : ℚ×ℚ) : ℚ×ℚ :=
  (((coefficient bits q).1 : ℚ)/(2^bits : ℚ),((coefficient bits q).2 : ℚ)/(2^bits : ℚ))
def error (bits : ℕ) (qs : List (ℚ×ℚ)) : ℚ := (qs.map (fun q => qsize (sub q (rounded bits q)))).sum

theorem error_nonneg (bits : ℕ) (qs : List (ℚ×ℚ)) : 0≤error bits qs := by
  apply List.sum_nonneg
  intro q hq
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hq
  exact add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem coefficient_value (bits : ℕ) (q : ℚ×ℚ) :
    Coefficients.normalizer (rounded bits q)=
      GaussianInt.toComplex ⟨(coefficient bits q).1,(coefficient bits q).2⟩/(2^bits : ℂ) := by
  simp only [rounded,Coefficients.normalizer,GaussianInt.toComplex_def',Rat.cast_div,
    Rat.cast_intCast,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem horner_rounding (bits : ℕ) (qs : List (ℚ×ℚ)) (u : ℂ) (hu : ‖u‖=1) :
    ‖horner qs u-(coefficientCircuit (qs.map (coefficient bits))).evaluate GaussianInt.toComplex u/(2^bits : ℂ)‖≤(error bits qs : ℝ) := by
  induction qs with
  | nil => simp [horner,coefficientCircuit,Circuit.evaluate,error]
  | cons q qs ih =>
    have he : horner (q::qs) u-(coefficientCircuit ((q::qs).map (coefficient bits))).evaluate GaussianInt.toComplex u/(2^bits : ℂ)=
        Coefficients.normalizer (sub q (rounded bits q))+u*(horner qs u-(coefficientCircuit (qs.map (coefficient bits))).evaluate GaussianInt.toComplex u/(2^bits : ℂ)) := by
      simp only [horner,List.map_cons,coefficientCircuit,Circuit.evaluate,centre_sub,coefficient_value]
      ring
    rw [he]
    have hc := normalizer_qsize (sub q (rounded bits q))
    have hm : ‖u*(horner qs u-(coefficientCircuit (qs.map (coefficient bits))).evaluate GaussianInt.toComplex u/(2^bits : ℂ))‖≤(error bits qs : ℝ) := by
      simpa only [norm_mul,hu,one_mul] using ih
    exact (norm_add_le _ _).trans (by simpa only [error,List.map_cons,List.sum_cons,Rat.cast_add] using add_le_add hc hm)

structure Polynomial where
  coefficients : List (ℚ×ℚ)
  pole : ℕ
noncomputable def Polynomial.eval (p : Polynomial) (u : ℂ) : ℂ := horner p.coefficients u/u^p.pole
def Polynomial.mass (p : Polynomial) : ℚ := (p.coefficients.map qsize).sum

def Polynomial.payload (p : Polynomial) (bits : ℕ) (radius : ℚ) : CoefficientData×ℚ :=
  (⟨p.pole,bits,p.coefficients.map (coefficient bits)⟩,max radius 0+error bits p.coefficients)

theorem Polynomial.payload_contains (p : Polynomial) (bits : ℕ) (radius : ℚ) (u z : ℂ)
    (hu : ‖u‖=1) (hz : ‖z-p.eval u‖≤(radius : ℝ)) :
    (factorPayloadBall (p.payload bits radius)).Contains u z := by
  have he := horner_rounding bits p.coefficients u hu
  have hp : ‖p.eval u-(factorPayloadBall (p.payload bits radius)).eval u‖≤(error bits p.coefficients : ℝ) := by
    change ‖horner p.coefficients u/u^p.pole-
      (coefficientCircuit (p.coefficients.map (coefficient bits))).evaluate GaussianInt.toComplex u/(2^bits : ℂ)/u^p.pole‖≤_
    rw [←sub_div,norm_div,norm_pow,hu,one_pow,div_one]
    exact he
  have hr : 0≤max radius 0+error bits p.coefficients := add_nonneg (le_max_right _ _) (error_nonneg _ _)
  change ‖z-(factorPayloadBall (p.payload bits radius)).eval u‖≤_
  calc
    _ = ‖(z-p.eval u)+(p.eval u-(factorPayloadBall (p.payload bits radius)).eval u)‖ := by congr 1; ring
    _ ≤ ‖z-p.eval u‖+‖p.eval u-(factorPayloadBall (p.payload bits radius)).eval u‖ := norm_add_le _ _
    _ ≤ (radius : ℝ)+(error bits p.coefficients : ℝ) := add_le_add hz hp
    _ ≤ _ := by
      change (radius : ℝ)+(error bits p.coefficients : ℝ)≤((max (max radius 0+error bits p.coefficients) 0 : ℚ) : ℝ)
      rw [max_eq_left hr,Rat.cast_add]
      have hr0 : (radius : ℝ)≤((max radius 0 : ℚ) : ℝ) := Rat.cast_le.mpr (le_max_left radius 0)
      linarith

theorem Polynomial.payload_encloses {a h : ℚ} (p : Polynomial) (bits : ℕ) (radius : ℚ) (f : ℝ → ℂ)
    (hf : ∀t∈Set.Icc (a : ℝ) ((a+h : ℚ) : ℝ),∀u : ℂ,‖u‖=1 →
      (t : ℂ)=(a : ℂ)+(h : ℂ)/2+(h : ℂ)*(u+u⁻¹)/4 → ‖f t-p.eval u‖≤(radius : ℝ)) :
    Ball.Encloses a h (factorPayloadBall (p.payload bits radius)) f := by
  intro t ht u hu he
  exact p.payload_contains bits radius u (f t) hu (hf t ht u hu he)

private theorem horner_mass (qs : List (ℚ×ℚ)) (u : ℂ) (hu : ‖u‖=1) :
    ‖horner qs u‖≤((qs.map qsize).sum : ℚ) := by
  induction qs with
  | nil => simp [horner]
  | cons q qs ih =>
    have hh := norm_add_le (Coefficients.normalizer q) (u*horner qs u)
    rw [norm_mul,hu,one_mul] at hh
    exact hh.trans (by simpa only [List.map_cons,List.sum_cons,Rat.cast_add] using add_le_add (normalizer_qsize q) ih)
theorem Polynomial.norm_le (p : Polynomial) (u : ℂ) (hu : ‖u‖=1) : ‖p.eval u‖≤(p.mass : ℝ) := by
  simpa only [Polynomial.eval,Polynomial.mass,norm_div,norm_pow,hu,one_pow,div_one] using horner_mass p.coefficients u hu

def affineCoefficients (c0 c1 : ℚ×ℚ) : List (ℚ×ℚ) → ℕ → List (ℚ×ℚ)
  | [],_ => []
  | q::qs,0 => add c0 (qmul c1 q)::qs.map (qmul c1)
  | q::qs,k+1 => qmul c1 q::affineCoefficients c0 c1 qs k

def Polynomial.affine (p : Polynomial) (c0 c1 : ℚ×ℚ) : Polynomial :=
  ⟨affineCoefficients c0 c1 p.coefficients p.pole,p.pole⟩
private theorem horner_scale (qs : List (ℚ×ℚ)) (c : ℚ×ℚ) (u : ℂ) :
    horner (qs.map (qmul c)) u=Coefficients.normalizer c*horner qs u := by
  induction qs with
  | nil => simp [horner]
  | cons q qs ih => simp only [List.map_cons,horner,normalizer_qmul,ih]; ring
private theorem affine_horner (qs : List (ℚ×ℚ)) (k : ℕ) (hk : k<qs.length)
    (c0 c1 : ℚ×ℚ) (u : ℂ) :
    horner (affineCoefficients c0 c1 qs k) u=Coefficients.normalizer c0*u^k+Coefficients.normalizer c1*horner qs u := by
  induction qs generalizing k with
  | nil => simp at hk
  | cons q qs ih =>
    cases k with
    | zero => simp only [affineCoefficients,horner,centre_add,normalizer_qmul,horner_scale,pow_zero]; ring
    | succ k =>
      have ht : k<qs.length := by simpa using hk
      simp only [affineCoefficients,horner,normalizer_qmul,ih k ht,pow_succ]
      ring

theorem Polynomial.affine_eval (p : Polynomial) (c0 c1 : ℚ×ℚ) (u : ℂ)
    (hp : p.pole<p.coefficients.length) (hu : u≠0) :
    (p.affine c0 c1).eval u=Coefficients.normalizer c0+Coefficients.normalizer c1*p.eval u := by
  simp only [Polynomial.affine,Polynomial.eval,affine_horner _ _ hp]
  field_simp [hu]
  <;> ring

#print axioms Polynomial.payload_encloses
#print axioms Polynomial.affine_eval
end CatalanCore.Uniform.Decay.Machine.Direct.Short
