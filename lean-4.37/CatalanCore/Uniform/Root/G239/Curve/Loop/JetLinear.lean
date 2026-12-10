module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.JetRepresentation
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RepresentationSum

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open scoped BigOperators

theorem zipWith_ofFn_eq {A B C : Type*} {n : ℕ} (f : A → B → C)
    (p : Fin n → A) (q : Fin n → B) :
    List.zipWith f (List.ofFn p) (List.ofFn q)=List.ofFn (fun i => f (p i) (q i)) := by
  apply List.ext_getElem <;> simp

noncomputable def Jet.Realizes.add {n : ℕ} {bases : Powers} {width scale : ℕ} {p q : Jet}
    {f g : (Fin n → ℝ) → ℂ → ℂ}
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d)
    (hp : p.Realizes n bases width scale f) (hq : q.Realizes n bases width scale g) :
    (p.add bases width q).Realizes n bases width scale (fun η z => f η z+g η z) where
  centreFunction := fun z => hp.centreFunction z+hq.centreFunction z
  firstFunction := fun i z => hp.firstFunction i z+hq.firstFunction i z
  firstPoly := fun i => (hp.firstPoly i).add bases width (hq.firstPoly i)
  first_eq := by simp only [Jet.add,hp.first_eq,hq.first_eq,zipWith_ofFn_eq]
  centre_enc := hp.centre_enc.add ha hb hc hd hq.centre_enc
  first_enc := fun i => (hp.first_enc i).add ha hb hc hd (hq.first_enc i)
  centre_bound := by
    intro z hz
    simpa only [Jet.add,Bounds.add,Nat.cast_add,add_div] using
      (norm_add_le _ _).trans (add_le_add (hp.centre_bound z hz) (hq.centre_bound z hz))
  linear_bound := by
    intro z hz
    calc
      _ ≤ ∑ i, (‖hp.firstFunction i z‖+‖hq.firstFunction i z‖) :=
        Finset.sum_le_sum (fun i _ => norm_add_le _ _)
      _ = (∑ i, ‖hp.firstFunction i z‖)+(∑ i, ‖hq.firstFunction i z‖) := Finset.sum_add_distrib
      _ ≤ _ := by simpa only [Jet.add,Bounds.add,Nat.cast_add,add_div] using
          add_le_add (hp.linear_bound z hz) (hq.linear_bound z hz)
  remainder_bound := by
    intro η hη z hz
    rw [affineLinear_add]
    have he : f η z+g η z-(hp.centreFunction z+hq.centreFunction z)-
        (affineLinear (fun i => hp.firstFunction i z) η+affineLinear (fun i => hq.firstFunction i z) η)=
        (f η z-hp.centreFunction z-affineLinear (fun i => hp.firstFunction i z) η)+
        (g η z-hq.centreFunction z-affineLinear (fun i => hq.firstFunction i z) η) := by ring
    rw [he]
    simpa only [Jet.add,Bounds.add,Nat.cast_add,add_div] using
      (norm_add_le _ _).trans (add_le_add (hp.remainder_bound η hη z hz) (hq.remainder_bound η hη z hz))

noncomputable def Jet.Realizes.neg {n : ℕ} {bases : Powers} {width scale : ℕ} {p : Jet}
    {f : (Fin n → ℝ) → ℂ → ℂ} (hp : p.Realizes n bases width scale f) :
    p.neg.Realizes n bases width scale (fun η z => -f η z) where
  centreFunction := fun z => -hp.centreFunction z
  firstFunction := fun i z => -hp.firstFunction i z
  firstPoly := fun i => (hp.firstPoly i).neg
  first_eq := by simp only [Jet.neg,hp.first_eq,List.map_ofFn,Function.comp_def]
  centre_enc := hp.centre_enc.neg
  first_enc := fun i => (hp.first_enc i).neg
  centre_bound := by simpa only [norm_neg,Jet.neg] using hp.centre_bound
  linear_bound := by simpa only [norm_neg,Jet.neg] using hp.linear_bound
  remainder_bound := by
    intro η hη z hz
    have he : affineLinear (fun i => -hp.firstFunction i z) η=
        -affineLinear (fun i => hp.firstFunction i z) η := by simp [affineLinear,Finset.sum_neg_distrib]
    rw [he]
    have he' : -f η z-(-hp.centreFunction z)-(-affineLinear (fun i => hp.firstFunction i z) η)=
        -(f η z-hp.centreFunction z-affineLinear (fun i => hp.firstFunction i z) η) := by ring
    rw [he',norm_neg]
    exact hp.remainder_bound η hη z hz

#print axioms Jet.Realizes.add
#print axioms Jet.Realizes.neg
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
