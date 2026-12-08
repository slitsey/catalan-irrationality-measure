module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Flatten
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.PrincipalPoint
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteMoments
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.SheetFactor
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner.Integrals SolveAux
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true
set_option maxHeartbeats 1000000
structure FiniteInput where
  xi : Ball
  eta : Ball
  amplitude : Ball
  endpoint : Ball
  roots : List Ball
  poles : List Ball
namespace FiniteInput
structure Encloses (a h : ℚ) (p : FiniteInput) (g : FiniteFactors) : Prop where
  xi : Ball.Encloses a h p.xi (fun _ => (g.ξ : ℂ))
  eta : Ball.Encloses a h p.eta (fun _ => (g.η : ℂ))
  amplitude : Ball.Encloses a h p.amplitude (fun _ => (g.A : ℂ))
  endpoint : Ball.Encloses a h p.endpoint (fun _ => (g.q : ℂ))
  roots : List.Forall₂ (fun b (r : ℝ) => Ball.Encloses a h b (fun _ => (r : ℂ))) p.roots g.roots
  poles : List.Forall₂ (fun b (r : ℝ) => Ball.Encloses a h b (fun _ => (r : ℂ))) p.poles g.poles

def upper (p : FiniteInput) (A : Arithmetic) : Ball := A.add p.xi (A.mul p.eta A.imaginary)
def lower (p : FiniteInput) (A : Arithmetic) : Ball := A.sub p.xi (A.mul p.eta A.imaginary)
def direction (p : FiniteInput) (A : Arithmetic) : Ball := A.sub p.endpoint (p.upper A)
def path (p : FiniteInput) (A : Arithmetic) (m : ℕ) (t : Ball) : Ball :=
  A.add (p.upper A) (A.mul (A.betaTime m t) (p.direction A))
def endpointFactor (A : Arithmetic) (m : ℕ) (t : Ball) : Ball :=
  A.add (A.rational 1) (A.mul (A.rational m) t)
def factors (A : Arithmetic) (z : Ball) (rs : List Ball) : Ball :=
  A.product (rs.map (A.sub z))
def conditional (A : Arithmetic) (b : Bool) (z : Ball) : Ball := if b then z else A.rational 1

theorem conditional_encloses {A : Arithmetic} (H : A.Sound) {a h : ℚ} (b : Bool)
    {z : Ball} {f : ℝ → ℂ} (hz : Ball.Encloses a h z f) :
    Ball.Encloses a h (conditional A b z) (fun s => if b then f s else 1) := by
  cases b <;> simp only [conditional, Bool.false_eq_true, ↓reduceIte]
  · simpa only [Rat.cast_one] using H.rational a h 1
  · exact hz

theorem Encloses.upper {a h : ℚ} {p : FiniteInput} {g : FiniteFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) :
    Ball.Encloses a h (p.upper A) (fun _ => upperTip g.ξ g.η) :=
  H.add a h _ _ _ _ hp.xi (H.mul a h _ _ _ _ hp.eta (H.imaginary a h))
theorem Encloses.lower {a h : ℚ} {p : FiniteInput} {g : FiniteFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) :
    Ball.Encloses a h (p.lower A) (fun _ => lowerTip g.ξ g.η) :=
  H.sub hp.xi (H.mul a h _ _ _ _ hp.eta (H.imaginary a h))
theorem Encloses.direction {a h : ℚ} {p : FiniteInput} {g : FiniteFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) :
    Ball.Encloses a h (p.direction A) (fun _ => (g.q : ℂ)-upperTip g.ξ g.η) :=
  H.sub hp.endpoint (hp.upper H)
theorem Encloses.path {a h : ℚ} {p : FiniteInput} {g : FiniteFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) {t : Ball}
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (m : ℕ) :
    Ball.Encloses a h (p.path A m t) (g.path m) :=
  H.add a h _ _ _ _ (hp.upper H) (H.mul a h _ _ _ _ (H.betaTime ht m) (hp.direction H))
theorem endpointFactor_encloses {a h : ℚ} {A : Arithmetic} (H : A.Sound) {t : Ball}
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (m : ℕ) :
    Ball.Encloses a h (endpointFactor A m t) (FiniteFactors.endpointFactor m) := by
  have hm : Ball.Encloses a h (A.rational m) (fun _ => (m : ℂ)) := by
    simpa only [Rat.cast_natCast] using H.rational a h (m : ℚ)
  exact Arithmetic.encloses_congr (H.add a h _ _ _ _ (H.rational a h 1) (H.mul a h _ _ _ _ hm ht))
    (fun s => by simp [FiniteFactors.endpointFactor])
theorem factors_encloses {a h : ℚ} {A : Arithmetic} (H : A.Sound) {z : Ball} {Z : ℝ → ℂ}
    (hz : Ball.Encloses a h z Z) (bs : List Ball) (rs : List ℝ)
    (hrs : List.Forall₂ (fun b (r : ℝ) => Ball.Encloses a h b (fun _ => (r : ℂ))) bs rs) :
    Ball.Encloses a h (factors A z bs) (fun s => FiniteFactors.linearProduct rs (Z s)) := by
  have hh : List.Forall₂ (Ball.Encloses a h) (bs.map (A.sub z))
      (rs.map (fun (r : ℝ) s => Z s-(r : ℂ))) := by
    induction hrs with
    | nil => exact .nil
    | cons hr hrs ih => exact .cons (H.sub hz hr) ih
  exact Arithmetic.encloses_congr (H.product hh)
    (fun s => by simp only [FiniteFactors.linearProduct,List.map_map,Function.comp_def])

def radicand (p : FiniteInput) (A : Arithmetic) (atRoot : Bool) (m : ℕ) (t : Ball) : Ball :=
  A.mul (A.mul (A.mul (A.mul (A.mul (A.mul p.amplitude (p.direction A))
    (conditional A atRoot (A.sub (p.upper A) p.endpoint))) (A.betaTip t m))
    (conditional A atRoot (endpointFactor A m t))) (A.sub (p.path A m t) (p.lower A)))
    (factors A (p.path A m t) p.roots)
def denominator (p : FiniteInput) (A : Arithmetic) (atPole : Bool) (m : ℕ) (t : Ball) : Ball :=
  A.mul (A.mul (A.mul (A.rational 2) (conditional A atPole (A.sub (p.upper A) p.endpoint)))
    (conditional A atPole (endpointFactor A m t))) (factors A (p.path A m t) p.poles)

theorem Encloses.radicand {a h : ℚ} {p : FiniteInput} {g : FiniteFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) {t : Ball}
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (m : ℕ) :
    Ball.Encloses a h (p.radicand A g.atRoot m t) (g.radicand m) :=
  H.mul a h _ _ _ _ (H.mul a h _ _ _ _ (H.mul a h _ _ _ _ (H.mul a h _ _ _ _
    (H.mul a h _ _ _ _ (H.mul a h _ _ _ _ hp.amplitude (hp.direction H))
      (conditional_encloses H g.atRoot (H.sub (hp.upper H) hp.endpoint))) (H.betaTip ht m))
    (conditional_encloses H g.atRoot (endpointFactor_encloses H ht m)))
    (H.sub (hp.path H ht m) (hp.lower H)))
    (factors_encloses H (hp.path H ht m) p.roots g.roots hp.roots)
theorem Encloses.denominator {a h : ℚ} {p : FiniteInput} {g : FiniteFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) {t : Ball}
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (m : ℕ) :
    Ball.Encloses a h (p.denominator A g.atPole m t) (g.denominator m) := by
  change Ball.Encloses a h _ (fun s => g.denominator m s)
  simpa only [FiniteInput.denominator,Rat.cast_ofNat,FiniteFactors.denominator] using
    H.mul a h _ _ _ _ (H.mul a h _ _ _ _ (H.mul a h _ _ _ _ (H.rational a h 2)
      (conditional_encloses H g.atPole (H.sub (hp.upper H) hp.endpoint)))
      (conditional_encloses H g.atPole (endpointFactor_encloses H ht m)))
      (factors_encloses H (hp.path H ht m) p.poles g.poles hp.poles)

def momentNumerator (p : FiniteInput) (A : Arithmetic) (k j exponent : ℕ) (c t kernel : Ball) : Ball :=
  A.mul (A.mul (A.mul (A.mul (A.mul (A.mul c (A.rational ((2*k : ℕ) : ℚ))) (A.rational ((2*k+1 : ℕ) : ℚ)))
    (A.pow (p.direction A) (j+1))) (A.pow (A.oneMinus t) exponent))
    (A.pow (endpointFactor A (2*k) t) j)) kernel

theorem Encloses.momentNumerator {a h : ℚ} {p : FiniteInput} {g : FiniteFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) {t c kernel : Ball}
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (k j : ℕ) (C : ℂ) (K : Polynomial ℂ)
    (hc : Ball.Encloses a h c (fun _ => C))
    (hk : Ball.Encloses a h kernel (fun s => K.eval (g.path (2*k) s))) :
    Ball.Encloses a h (p.momentNumerator A k j (g.momentExponent k j) c t kernel)
      (fun s => (g.momentNumerator k j C K).eval (s : ℂ)) := by
  have hn (n : ℕ) : Ball.Encloses a h (A.rational n) (fun _ => (n : ℂ)) := by
    simpa only [Rat.cast_natCast] using H.rational a h (n : ℚ)
  have h0 := H.mul a h _ _ _ _ hc (hn (2*k))
  have h1 := H.mul a h _ _ _ _ h0 (hn (2*k+1))
  have h2 := H.mul a h _ _ _ _ h1 (H.pow (hp.direction H) (j+1))
  have h3 := H.mul a h _ _ _ _ h2 (H.pow (H.oneMinus ht) (g.momentExponent k j))
  have h4 := H.mul a h _ _ _ _ h3 (H.pow (endpointFactor_encloses H ht (2*k)) j)
  have h5 := H.mul a h _ _ _ _ h4 hk
  exact Arithmetic.encloses_congr h5
    (fun s => (FiniteFactors.momentNumerator_eval g k j C K s).symm)

def radicalPoint (A : Arithmetic) (atRoot : Bool)
    (amplitude direction endpointRoot tip endpointTime conjugate : Ball) (roots : List Ball) : Ball :=
  A.mul (A.mul (A.mul (A.mul (A.mul (A.mul amplitude direction)
    (conditional A atRoot endpointRoot)) tip) (conditional A atRoot endpointTime)) conjugate) (A.product roots)

theorem radicalPoint_encloses {a h : ℚ} {A : Arithmetic} (H : A.Sound)
    (g : FiniteFactors) (m : ℕ) (t0 : ℝ)
    (amplitude direction endpointRoot tip endpointTime conjugate : Ball) (roots : List Ball)
    (hA : Ball.Encloses a h amplitude (fun _ => Complex.sqrt (g.A : ℂ)))
    (hD : Ball.Encloses a h direction (fun _ => Complex.sqrt ((g.q : ℂ)-upperTip g.ξ g.η)))
    (hE : Ball.Encloses a h endpointRoot (fun _ => Complex.sqrt (upperTip g.ξ g.η-(g.q : ℂ))))
    (hT : Ball.Encloses a h tip (fun _ => Complex.sqrt (betaTipFactor m t0 : ℂ)))
    (hF : Ball.Encloses a h endpointTime (fun _ => Complex.sqrt (FiniteFactors.endpointFactor m t0)))
    (hC : Ball.Encloses a h conjugate (fun _ => Complex.sqrt (g.path m t0-lowerTip g.ξ g.η)))
    (hRoots : List.Forall₂ (fun b (r : ℝ) => Ball.Encloses a h b
      (fun _ => Complex.sqrt (g.path m t0-(r : ℂ)))) roots g.roots) :
    Ball.Encloses a h (radicalPoint A g.atRoot amplitude direction endpointRoot tip endpointTime conjugate roots)
      (fun _ => g.radical m t0) := by
  have hr : List.Forall₂ (Ball.Encloses a h) roots
      (g.roots.map (fun (r : ℝ) _ => Complex.sqrt (g.path m t0-(r : ℂ)))) := by
    generalize g.roots = rs at hRoots ⊢
    induction hRoots with
    | nil => exact .nil
    | cons hp hs ih => exact .cons hp ih
  exact Arithmetic.encloses_congr
    (H.mul a h _ _ _ _ (H.mul a h _ _ _ _ (H.mul a h _ _ _ _ (H.mul a h _ _ _ _
      (H.mul a h _ _ _ _ (H.mul a h _ _ _ _ hA hD) (conditional_encloses H g.atRoot hE)) hT)
      (conditional_encloses H g.atRoot hF)) hC) (H.product hr))
    (fun _ => by simp only [FiniteFactors.radical,realRootProduct,List.map_map,Function.comp_def])

/-- Principal-root arguments at the sign point, in actual radical order. -/
noncomputable def radicalArguments (g : FiniteFactors) (m : ℕ) (t : ℝ) : List ℂ :=
  [(g.A : ℂ),(g.q : ℂ)-upperTip g.ξ g.η] ++
    (if g.atRoot then [upperTip g.ξ g.η-(g.q : ℂ)] else []) ++
    [(betaTipFactor m t : ℂ)] ++
    (if g.atRoot then [FiniteFactors.endpointFactor m t] else []) ++
    [g.path m t-lowerTip g.ξ g.η] ++ g.roots.map (fun (r : ℝ) => g.path m t-(r : ℂ))

theorem radicalArguments_product (g : FiniteFactors) (m : ℕ) (t : ℝ) :
    ((radicalArguments g m t).map Complex.sqrt).prod=g.radical m t := by
  cases he : g.atRoot <;>
    simp [radicalArguments,he,FiniteFactors.radical,realRootProduct,List.map_map,Function.comp_def] <;> ring

theorem radicalPointDisk_contains (g : FiniteFactors) (m : ℕ) (t : ℝ)
    (disks : List Lowner.Numbers.Enclosures.Sheet.Disk)
    (hs : List.Forall₂ Lowner.Numbers.Enclosures.Sheet.Disk.Contains disks
      ((radicalArguments g m t).map Complex.sqrt)) :
    (pointProduct disks).Contains (g.radical m t) := by
  rw [←radicalArguments_product]
  exact pointProduct_contains disks _ hs

theorem radicalPoints_checked (g : FiniteFactors) (m : ℕ) (t : ℝ)
    (ps : List PrincipalPoint)
    (hs : List.Forall₂ (fun p z => p.argument.Contains z) ps (radicalArguments g m t))
    (hc : ps.all PrincipalPoint.check=true) :
    (pointProduct (ps.map PrincipalPoint.root)).Contains (g.radical m t) :=
  radicalPointDisk_contains g m t _ (principalPoints_sound ps _ hs hc)

#print axioms radicalPoints_checked
#print axioms radicalPoint_encloses
#print axioms Encloses.radicand
#print axioms Encloses.denominator
#print axioms Encloses.momentNumerator
end FiniteInput
end CatalanCore.Uniform.Decay.Machine.Direct

