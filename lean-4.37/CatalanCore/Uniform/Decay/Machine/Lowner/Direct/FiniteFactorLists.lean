module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Finite
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.FiniteInput
open Lowner.Integrals
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true
local infixr:65 " ++₂ " => List.rel_append

def optional {α : Type} (b : Bool) (v : α) : List α := if b then [v] else []
private theorem optional_encloses {a h : ℚ} (b : Bool) {p : Ball} {f : ℝ → ℂ}
    (hp : Ball.Encloses a h p f) : List.Forall₂ (Ball.Encloses a h) (optional b p) (optional b f) := by
  cases b
  · exact .nil
  · exact .cons hp .nil
private theorem replicate_encloses {a h : ℚ} {p : Ball} {f : ℝ → ℂ}
    (hp : Ball.Encloses a h p f) (n : ℕ) :
    List.Forall₂ (Ball.Encloses a h) (List.replicate n p) (List.replicate n f) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons hp ih

def radicandFactors (p : FiniteInput) (A : Arithmetic) (atRoot : Bool) (m : ℕ) (t : Ball) : List Ball :=
  [p.amplitude,p.direction A] ++ optional atRoot (A.sub (p.upper A) p.endpoint) ++
    [A.betaTip t m] ++ optional atRoot (endpointFactor A m t) ++
    [A.sub (p.path A m t) (p.lower A)] ++ p.roots.map (A.sub (p.path A m t))
noncomputable def radicandFunctions (g : FiniteFactors) (m : ℕ) : List (ℝ → ℂ) :=
  [fun (_ : ℝ) => (g.A : ℂ),fun (_ : ℝ) => (g.q : ℂ)-upperTip g.ξ g.η] ++
    optional g.atRoot (fun (_ : ℝ) => upperTip g.ξ g.η-(g.q : ℂ)) ++
    [fun (s : ℝ) => (betaTipFactor m s : ℂ)] ++ optional g.atRoot (FiniteFactors.endpointFactor m) ++
    [fun (s : ℝ) => g.path m s-lowerTip g.ξ g.η] ++ g.roots.map (fun (r : ℝ) s => g.path m s-(r : ℂ))
def denominatorFactors (p : FiniteInput) (A : Arithmetic) (atPole : Bool) (m : ℕ) (t : Ball) : List Ball :=
  [A.rational 2] ++ optional atPole (A.sub (p.upper A) p.endpoint) ++
    optional atPole (endpointFactor A m t) ++ p.poles.map (A.sub (p.path A m t))
noncomputable def denominatorFunctions (g : FiniteFactors) (m : ℕ) : List (ℝ → ℂ) :=
  [fun (_ : ℝ) => 2] ++ optional g.atPole (fun (_ : ℝ) => upperTip g.ξ g.η-(g.q : ℂ)) ++
    optional g.atPole (FiniteFactors.endpointFactor m) ++ g.poles.map (fun (r : ℝ) s => g.path m s-(r : ℂ))
def momentFactors (p : FiniteInput) (A : Arithmetic) (k j exponent : ℕ) (c t kernel : Ball) : List Ball :=
  [c,A.rational ((2*k : ℕ) : ℚ),A.rational ((2*k+1 : ℕ) : ℚ)] ++
    List.replicate (j+1) (p.direction A) ++ List.replicate exponent (A.oneMinus t) ++
    List.replicate j (endpointFactor A (2*k) t) ++ [kernel]
noncomputable def momentFunctions (g : FiniteFactors) (k j : ℕ) (c : ℂ) (K : Polynomial ℂ) : List (ℝ → ℂ) :=
  [fun (_ : ℝ) => c,fun (_ : ℝ) => (2*k : ℕ),fun (_ : ℝ) => (2*k+1 : ℕ)] ++
    List.replicate (j+1) (fun (_ : ℝ) => (g.q : ℂ)-upperTip g.ξ g.η) ++
    List.replicate (g.momentExponent k j) (fun (s : ℝ) => 1-(s : ℂ)) ++
    List.replicate j (FiniteFactors.endpointFactor (2*k)) ++ [fun (s : ℝ) => K.eval (g.path (2*k) s)]

private theorem mapped_factors {a h : ℚ} {A : Arithmetic} (H : A.Sound) {z : Ball} {Z : ℝ → ℂ}
    (hz : Ball.Encloses a h z Z) (bs : List Ball) (rs : List ℝ)
    (hr : List.Forall₂ (fun b (r : ℝ) => Ball.Encloses a h b (fun (_ : ℝ) => (r : ℂ))) bs rs) :
    List.Forall₂ (Ball.Encloses a h) (bs.map (A.sub z)) (rs.map (fun (r : ℝ) s => Z s-(r : ℂ))) := by
  induction hr with
  | nil => exact .nil
  | cons hp hs ih => exact .cons (H.sub hz hp) ih

theorem Encloses.radicandFactors {a h : ℚ} {p : FiniteInput} {g : FiniteFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) {t : Ball}
    (ht : Ball.Encloses a h t (fun (s : ℝ) => (s : ℂ))) (m : ℕ) :
    List.Forall₂ (Ball.Encloses a h) (p.radicandFactors A g.atRoot m t) (radicandFunctions g m) := by
  have he := (List.Forall₂.cons hp.amplitude (.cons (hp.direction H) .nil)) ++₂
    ((optional_encloses g.atRoot (H.sub (hp.upper H) hp.endpoint)) ++₂
      ((List.Forall₂.cons (H.betaTip ht m) .nil) ++₂
        ((optional_encloses g.atRoot (endpointFactor_encloses H ht m)) ++₂
          ((List.Forall₂.cons (H.sub (hp.path H ht m) (hp.lower H)) .nil) ++₂
            (mapped_factors H (hp.path H ht m) p.roots g.roots hp.roots)))))
  simpa only [FiniteInput.radicandFactors,radicandFunctions,List.append_assoc] using he

theorem Encloses.denominatorFactors {a h : ℚ} {p : FiniteInput} {g : FiniteFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) {t : Ball}
    (ht : Ball.Encloses a h t (fun (s : ℝ) => (s : ℂ))) (m : ℕ) :
    List.Forall₂ (Ball.Encloses a h) (p.denominatorFactors A g.atPole m t) (denominatorFunctions g m) := by
  have h2 : Ball.Encloses a h (A.rational 2) (fun (_ : ℝ) => (2 : ℂ)) := by
    simpa only [Rat.cast_ofNat] using H.rational a h 2
  have he := (List.Forall₂.cons h2 .nil) ++₂
    ((optional_encloses g.atPole (H.sub (hp.upper H) hp.endpoint)) ++₂
      ((optional_encloses g.atPole (endpointFactor_encloses H ht m)) ++₂
        (mapped_factors H (hp.path H ht m) p.poles g.poles hp.poles)))
  simpa only [FiniteInput.denominatorFactors,denominatorFunctions,List.append_assoc] using he

theorem Encloses.momentFactors {a h : ℚ} {p : FiniteInput} {g : FiniteFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) {t c kernel : Ball}
    (ht : Ball.Encloses a h t (fun (s : ℝ) => (s : ℂ))) (k j : ℕ) (C : ℂ) (K : Polynomial ℂ)
    (hc : Ball.Encloses a h c (fun (_ : ℝ) => C))
    (hk : Ball.Encloses a h kernel (fun (s : ℝ) => K.eval (g.path (2*k) s))) :
    List.Forall₂ (Ball.Encloses a h) (p.momentFactors A k j (g.momentExponent k j) c t kernel)
      (momentFunctions g k j C K) := by
  have hn (n : ℕ) : Ball.Encloses a h (A.rational n) (fun (_ : ℝ) => (n : ℂ)) := by
    simpa only [Rat.cast_natCast] using H.rational a h (n : ℚ)
  have he := (List.Forall₂.cons hc (.cons (hn (2*k)) (.cons (hn (2*k+1)) .nil))) ++₂
    ((replicate_encloses (hp.direction H) (j+1)) ++₂
      ((replicate_encloses (H.oneMinus ht) (g.momentExponent k j)) ++₂
        ((replicate_encloses (endpointFactor_encloses H ht (2*k)) j) ++₂ (.cons hk .nil))))
  simpa only [FiniteInput.momentFactors,momentFunctions,List.append_assoc] using he

theorem radicandFunctions_prod (g : FiniteFactors) (m : ℕ) (t : ℝ) :
    ((radicandFunctions g m).map (fun f => f t)).prod=g.radicand m t := by
  cases he : g.atRoot <;> simp [radicandFunctions,optional,he,FiniteFactors.radicand,FiniteFactors.linearProduct,List.map_map,Function.comp_def] <;> ring

theorem denominatorFunctions_prod (g : FiniteFactors) (m : ℕ) (t : ℝ) :
    ((denominatorFunctions g m).map (fun f => f t)).prod=g.denominator m t := by
  cases he : g.atPole <;> simp [denominatorFunctions,optional,he,FiniteFactors.denominator,FiniteFactors.linearProduct,List.map_map,Function.comp_def] <;> ring

theorem momentFunctions_prod (g : FiniteFactors) (k j : ℕ) (c : ℂ) (K : Polynomial ℂ) (t : ℝ) :
    ((momentFunctions g k j c K).map (fun f => f t)).prod=(g.momentNumerator k j c K).eval (t : ℂ) := by
  simp [momentFunctions,FiniteFactors.momentNumerator_eval,List.map_replicate]
  <;> ring

theorem radicandFunctions_at (g : FiniteFactors) (m : ℕ) (t : ℝ) :
    (radicandFunctions g m).map (fun f => f t)=radicalArguments g m t := by
  cases he : g.atRoot <;> simp [radicandFunctions,radicalArguments,optional,he,List.map_map,Function.comp_def]

#print axioms Encloses.radicandFactors
#print axioms Encloses.denominatorFactors
#print axioms Encloses.momentFactors
#print axioms radicandFunctions_prod
#print axioms denominatorFunctions_prod
#print axioms momentFunctions_prod
end CatalanCore.Uniform.Decay.Machine.Direct.FiniteInput
