module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Infinity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.PrincipalPoint
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.InfinityInput
open Lowner.Integrals Lowner.Numbers.Enclosures.Sheet

noncomputable def radicalArguments (g : InfinityFactors) (m : ℕ) (t : ℝ) : List ℂ :=
  [(g.A : ℂ),(betaTipFactor m t : ℂ),g.factor m (lowerTip g.ξ g.η) t]++
    g.roots.map (fun (r : ℝ) => g.factor m (r : ℂ) t)

theorem radicalArguments_product (g : InfinityFactors) (m : ℕ) (t : ℝ) :
    ((radicalArguments g m t).map Complex.sqrt).prod=g.radical m t := by
  simp only [radicalArguments,List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,
    InfinityFactors.radical,InfinityFactors.rootProduct,List.map_map,Function.comp_def]
  ring

theorem radicalPoints_checked (g : InfinityFactors) (m : ℕ) (t : ℝ)
    (ps : List PrincipalPoint)
    (hs : List.Forall₂ (fun p z => p.argument.Contains z) ps (radicalArguments g m t))
    (hc : ps.all PrincipalPoint.check=true) :
    (pointProduct (ps.map PrincipalPoint.root)).Contains (g.radical m t) := by
  rw [←radicalArguments_product]
  exact pointProduct_contains _ _ (principalPoints_sound ps _ hs hc)

def argumentBalls (p : InfinityInput) (A : Arithmetic) (m : ℕ) (t : Ball) : List Ball :=
  [p.amplitude,A.betaTip t m,p.factor A m t (p.lower A)]++p.roots.map (p.factor A m t)

noncomputable def argumentFunctions (g : InfinityFactors) (m : ℕ) : List (ℝ → ℂ) :=
  [(fun _ => (g.A : ℂ)),(fun t => (betaTipFactor m t : ℂ)),g.factor m (lowerTip g.ξ g.η)]++
    g.roots.map (fun (r : ℝ) t => g.factor m (r : ℂ) t)

theorem Encloses.argumentBalls {a h : ℚ} {p : InfinityInput} {g : InfinityFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) {t : Ball}
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (m : ℕ) :
    List.Forall₂ (Ball.Encloses a h) (p.argumentBalls A m t) (argumentFunctions g m) := by
  have hrs := hp.roots
  have hr : List.Forall₂ (Ball.Encloses a h) (p.roots.map (p.factor A m t))
      (g.roots.map (fun (r : ℝ) s => g.factor m (r : ℂ) s)) := by
    generalize p.roots=bs at hrs ⊢
    generalize g.roots=rs at hrs ⊢
    induction hrs with
    | nil => exact .nil
    | cons h hs ih => exact .cons (hp.factor H _ ht h m) ih
  exact List.rel_append (.cons hp.amplitude (.cons (H.betaTip ht m) (.cons (hp.factor H _ ht (hp.lower H) m) .nil))) hr

#print axioms radicalArguments_product
#print axioms radicalPoints_checked
#print axioms Encloses.argumentBalls
end CatalanCore.Uniform.Decay.Machine.Direct.InfinityInput
