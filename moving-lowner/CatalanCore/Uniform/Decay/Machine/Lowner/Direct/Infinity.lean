module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Flatten
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Homogeneous
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityCover
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner.Integrals SolveAux
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

/-- Parameter balls retain the actual factor lists, with no independent
coefficient box between the geometric family and the packed products. -/
structure InfinityInput where
  xi : Ball
  eta : Ball
  amplitude : Ball
  roots : List Ball
  poles : List Ball

namespace InfinityInput
structure Encloses (a h : ℚ) (p : InfinityInput) (g : InfinityFactors) : Prop where
  xi : Ball.Encloses a h p.xi (fun _ => (g.ξ : ℂ))
  eta : Ball.Encloses a h p.eta (fun _ => (g.η : ℂ))
  amplitude : Ball.Encloses a h p.amplitude (fun _ => (g.A : ℂ))
  roots : List.Forall₂ (fun (b : Ball) (r : ℝ) => Ball.Encloses a h b (fun _ => (r : ℂ))) p.roots g.roots
  poles : List.Forall₂ (fun (b : Ball) (r : ℝ) => Ball.Encloses a h b (fun _ => (r : ℂ))) p.poles g.poles

def upper (p : InfinityInput) (A : Arithmetic) : Ball := A.add p.xi (A.mul p.eta A.imaginary)
def lower (p : InfinityInput) (A : Arithmetic) : Ball := A.sub p.xi (A.mul p.eta A.imaginary)
def denTime (A : Arithmetic) (m : ℕ) (t : Ball) : Ball := A.sub (A.rational 1) (A.betaTime m t)
def numTime (p : InfinityInput) (A : Arithmetic) (m : ℕ) (t : Ball) : Ball :=
  A.add (A.mul (p.upper A) (denTime A m t)) (A.betaTime m t)
def factor (p : InfinityInput) (A : Arithmetic) (m : ℕ) (t r : Ball) : Ball :=
  A.sub (p.numTime A m t) (A.mul r (denTime A m t))
def factors (p : InfinityInput) (A : Arithmetic) (m : ℕ) (t : Ball) (rs : List Ball) : Ball :=
  A.product (rs.map (p.factor A m t))
def radicand (p : InfinityInput) (A : Arithmetic) (m : ℕ) (t : Ball) : Ball :=
  A.mul (A.mul (A.mul p.amplitude (A.betaTip t m)) (p.factor A m t (p.lower A)))
    (p.factors A m t p.roots)
def denominator (p : InfinityInput) (A : Arithmetic) (m : ℕ) (t : Ball) : Ball :=
  A.mul (A.rational 2) (p.factors A m t p.poles)

theorem Encloses.upper {a h : ℚ} {p : InfinityInput} {g : InfinityFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) :
    Ball.Encloses a h (p.upper A) (fun _ => upperTip g.ξ g.η) :=
  H.add a h _ _ _ _ hp.xi (H.mul a h _ _ _ _ hp.eta (H.imaginary a h))
theorem Encloses.lower {a h : ℚ} {p : InfinityInput} {g : InfinityFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) :
    Ball.Encloses a h (p.lower A) (fun _ => lowerTip g.ξ g.η) :=
  H.sub hp.xi (H.mul a h _ _ _ _ hp.eta (H.imaginary a h))

theorem denTime_encloses {a h : ℚ} {A : Arithmetic} (H : A.Sound) {t : Ball}
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (m : ℕ) :
    Ball.Encloses a h (denTime A m t) (fun s => (InfinityFactors.compactDen m s : ℂ)) := by
  exact Arithmetic.encloses_congr (H.sub (H.rational a h 1) (H.betaTime ht m))
    (fun s => by simp [InfinityFactors.compactDen])

theorem Encloses.numTime {a h : ℚ} {p : InfinityInput} {g : InfinityFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) {t : Ball}
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (m : ℕ) :
    Ball.Encloses a h (p.numTime A m t) (fun s => g.compactNum m s) :=
  H.add a h _ _ _ _ (H.mul a h _ _ _ _ (hp.upper H) (denTime_encloses H ht m)) (H.betaTime ht m)

theorem Encloses.factor {a h : ℚ} {p : InfinityInput} {g : InfinityFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) {t r : Ball} (R : ℂ)
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (hr : Ball.Encloses a h r (fun _ => R)) (m : ℕ) :
    Ball.Encloses a h (p.factor A m t r) (fun s => g.factor m R s) :=
  H.sub (hp.numTime H ht m) (H.mul a h _ _ _ _ hr (denTime_encloses H ht m))

theorem Encloses.factors {a h : ℚ} {p : InfinityInput} {g : InfinityFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) {t : Ball}
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (m : ℕ) (bs : List Ball) (rs : List ℝ)
    (hrs : List.Forall₂ (fun (b : Ball) (r : ℝ) => Ball.Encloses a h b (fun _ => (r : ℂ))) bs rs) :
    Ball.Encloses a h (p.factors A m t bs) (fun s => g.product m rs s) := by
  have hh : List.Forall₂ (Ball.Encloses a h) (bs.map (p.factor A m t))
      (rs.map (fun (r : ℝ) s => g.factor m (r : ℂ) s)) := by
    induction hrs with
    | nil => exact .nil
    | cons hr hrs ih => exact .cons (hp.factor H _ ht hr m) ih
  exact Arithmetic.encloses_congr (H.product hh)
    (fun s => by simp only [InfinityFactors.product,List.map_map,Function.comp_def])

theorem Encloses.radicand {a h : ℚ} {p : InfinityInput} {g : InfinityFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) {t : Ball}
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (m : ℕ) :
    Ball.Encloses a h (p.radicand A m t) (fun s => g.radicand m s) :=
  H.mul a h _ _ _ _
    (H.mul a h _ _ _ _ (H.mul a h _ _ _ _ hp.amplitude (H.betaTip ht m))
      (hp.factor H _ ht (hp.lower H) m))
    (hp.factors H ht m p.roots g.roots hp.roots)

theorem Encloses.denominator {a h : ℚ} {p : InfinityInput} {g : InfinityFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) {t : Ball}
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (m : ℕ) :
    Ball.Encloses a h (p.denominator A m t) (fun s => g.denominator m s) := by
  simpa only [InfinityInput.denominator,Rat.cast_ofNat,InfinityFactors.denominator] using
    H.mul a h _ _ _ _ (H.rational a h 2) (hp.factors H ht m p.poles g.poles hp.poles)

/-- Both numerators use one homogenized kernel ball. -/
def phaseNumerator (p : InfinityInput) (A : Arithmetic) (m : ℕ) (t kernel : Ball) : Ball :=
  A.mul (A.mul (A.mul (A.rational ((m : ℚ)*(m+1))) kernel) (A.pow (A.oneMinus t) (2*m-1)))
    (A.add (A.rational 1) (A.mul (A.rational m) t))
def levelNumerator (p : InfinityInput) (A : Arithmetic) (m : ℕ) (t kernel : Ball) : Ball :=
  A.mul (A.mul (A.mul (A.rational ((m : ℚ)*(m+1))) kernel) (p.numTime A m t))
    (A.pow (A.oneMinus t) (m-1))

theorem Encloses.phaseNumerator {a h : ℚ} {p : InfinityInput} {g : InfinityFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) {t kernel : Ball}
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (m degree : ℕ) (K : Polynomial ℂ)
    (hk : Ball.Encloses a h kernel (fun s => (g.homogeneousNumerator m degree K).eval (s : ℂ))) :
    Ball.Encloses a h (p.phaseNumerator A m t kernel)
      (fun s => (g.phaseNumerator m degree K).eval (s : ℂ)) := by
  have hc : Ball.Encloses a h (A.rational ((m : ℚ)*(m+1))) (fun _ => (m : ℂ)*(m+1)) := by
    simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one] using H.rational a h ((m : ℚ)*(m+1))
  have hm : Ball.Encloses a h (A.rational m) (fun _ => (m : ℂ)) := by
    simpa only [Rat.cast_natCast] using H.rational a h (m : ℚ)
  exact Arithmetic.encloses_congr
    (H.mul a h _ _ _ _ (H.mul a h _ _ _ _ (H.mul a h _ _ _ _ hc hk) (H.pow (H.oneMinus ht) (2*m-1)))
      (H.add a h _ _ _ _ (H.rational a h 1) (H.mul a h _ _ _ _ hm ht)))
    (fun s => by simp only [InfinityFactors.phaseNumerator,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,FiniteFactors.endpointPolynomial,
      Polynomial.eval_add,Rat.cast_one])

theorem Encloses.levelNumerator {a h : ℚ} {p : InfinityInput} {g : InfinityFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) {t kernel : Ball}
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (m degree : ℕ) (K : Polynomial ℂ)
    (hk : Ball.Encloses a h kernel (fun s => (g.homogeneousNumerator m degree K).eval (s : ℂ))) :
    Ball.Encloses a h (p.levelNumerator A m t kernel)
      (fun s => (g.levelNumerator m degree K).eval (s : ℂ)) := by
  have hc : Ball.Encloses a h (A.rational ((m : ℚ)*(m+1))) (fun _ => (m : ℂ)*(m+1)) := by
    simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one] using H.rational a h ((m : ℚ)*(m+1))
  exact Arithmetic.encloses_congr
    (H.mul a h _ _ _ _ (H.mul a h _ _ _ _ (H.mul a h _ _ _ _ hc hk) (hp.numTime H ht m))
      (H.pow (H.oneMinus ht) (m-1)))
    (fun s => by simp only [InfinityFactors.levelNumerator,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,InfinityFactors.compactNumPolynomial_eval])


def radicalPoint (A : Arithmetic) (amplitude tip conjugate : Ball) (roots : List Ball) : Ball :=
  A.mul (A.mul (A.mul amplitude tip) conjugate) (A.product roots)

theorem radicalPoint_encloses {a h : ℚ} {A : Arithmetic} (H : A.Sound) (g : InfinityFactors) (m : ℕ) (t0 : ℝ)
    (amplitude tip conjugate : Ball) (roots : List Ball)
    (hA : Ball.Encloses a h amplitude (fun _ => Complex.sqrt (g.A : ℂ)))
    (hT : Ball.Encloses a h tip (fun _ => Complex.sqrt (betaTipFactor m t0 : ℂ)))
    (hC : Ball.Encloses a h conjugate (fun _ => Complex.sqrt (g.factor m (lowerTip g.ξ g.η) t0)))
    (hRoots : List.Forall₂ (fun (b : Ball) (r : ℝ) => Ball.Encloses a h b (fun _ => Complex.sqrt (g.factor m (r : ℂ) t0))) roots g.roots) :
    Ball.Encloses a h (radicalPoint A amplitude tip conjugate roots) (fun _ => g.radical m t0) := by
  have hr : List.Forall₂ (Ball.Encloses a h) roots (g.roots.map (fun (r : ℝ) _ => Complex.sqrt (g.factor m (r : ℂ) t0))) := by
    generalize he : g.roots=rs at hRoots ⊢
    clear he
    induction hRoots with
    | nil => exact .nil
    | cons hp hs ih => exact .cons hp ih
  exact Arithmetic.encloses_congr
    (H.mul a h _ _ _ _ (H.mul a h _ _ _ _ (H.mul a h _ _ _ _ hA hT) hC) (H.product hr))
    (fun _ => by simp only [InfinityFactors.radical,InfinityFactors.rootProduct,List.map_map,Function.comp_def])

#print axioms Encloses.radicand
#print axioms Encloses.denominator
#print axioms Encloses.phaseNumerator
#print axioms Encloses.levelNumerator
#print axioms radicalPoint_encloses
end InfinityInput
end CatalanCore.Uniform.Decay.Machine.Direct


