module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartProgram
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
 theorem chartCoefficients_rel {A B : Type*} {o : Operations A} {v : Operations B}
    {R : A → B → Prop} (h : o.Relates v R) {d : NormalizedData A} {e : NormalizedData B}
    {a : List A} {b : List B} {anchor height : A} {anchor' height' : B}
    (hd1 : R d.a1 e.a1) (hd2 : R d.a2 e.a2) (hd3 : R d.a3 e.a3)
    (hb1 : R d.b1 e.b1) (hb2 : R d.b2 e.b2) (hv : List.Forall₂ R a b)
    (hanchor : R anchor anchor') (hheight : R height height') (k : Fin 4) (power : ℕ) :
    List.Forall₂ R (chartCoefficients o d a k anchor height power)
      (chartCoefficients v e b k anchor' height' power) := by
  have hcs := h.sourceCoefficients hd1 hd2 hd3 hb1 hb2
    (h.getD hv (h.integer 0) 0) (h.getD hv (h.integer 0) 1)
    (h.getD hv (h.integer 0) 2) (h.getD hv (h.integer 0) 3)
  have hm : R (if k=0 then o.neg d.a1 else if k=1 then
      o.neg (o.add (o.add (o.integer 1) d.b1) d.b2) else o.integer 0)
    (if k=0 then v.neg e.a1 else if k=1 then
      v.neg (v.add (v.add (v.integer 1) e.b1) e.b2) else v.integer 0) := by
    split_ifs
    · exact h.neg hd1
    · exact h.neg (h.add (h.add (h.integer 1) hb1) hb2)
    · exact h.integer 0
  have hhs : List.Forall₂ (List.Forall₂ R)
      (if k=3 then corrected o d (Program.sourceCoefficients o d (a.getD 0 (o.integer 0)) (a.getD 1 (o.integer 0)) (a.getD 2 (o.integer 0)) (a.getD 3 (o.integer 0))) else ordinary o (Program.sourceCoefficients o d (a.getD 0 (o.integer 0)) (a.getD 1 (o.integer 0)) (a.getD 2 (o.integer 0)) (a.getD 3 (o.integer 0))) (if k=0 then o.neg d.a1 else if k=1 then o.neg (o.add (o.add (o.integer 1) d.b1) d.b2) else o.integer 0) (if k=0 ∨ k=2 then 10 else 9))
      (if k=3 then corrected v e (Program.sourceCoefficients v e (b.getD 0 (v.integer 0)) (b.getD 1 (v.integer 0)) (b.getD 2 (v.integer 0)) (b.getD 3 (v.integer 0))) else ordinary v (Program.sourceCoefficients v e (b.getD 0 (v.integer 0)) (b.getD 1 (v.integer 0)) (b.getD 2 (v.integer 0)) (b.getD 3 (v.integer 0))) (if k=0 then v.neg e.a1 else if k=1 then v.neg (v.add (v.add (v.integer 1) e.b1) e.b2) else v.integer 0) (if k=0 ∨ k=2 then 10 else 9)) := by
    by_cases hk : k=3
    · simp only [if_pos hk]
      exact corrected_rel h hcs hb1 hb2
    · simp only [if_neg hk]
      exact ordinary_rel h hcs hm _
  have hs := h.add h.coordinate (h.constant (1,0) ⟨1,0,0,0⟩)
  have hQ := h.pow hs power
  have hT := h.pow (h.add (h.integer 1) (h.neg hs)) power
  have hI := h.constant (0,1) ⟨0,0,0,0⟩
  have hZ := h.add (h.mul hanchor hQ) (h.mul (h.mul hI hheight) hT)
  have hZi := h.add hZ (h.mul hI hQ)
  have hzp := scalarPowers_rel h hZi 8
  have hhom := homogeneous_rel h hhs hZ hQ (if k=0 ∨ k=2 then 10 else 9)
  unfold chartCoefficients
  exact zipIdx_map_rel hhom _ _ (fun c d j hcd =>
    h.mul hcd (h.getD hzp (h.integer 0) (2*j))) 0

 theorem chartTerms_rel {A B : Type*} {o : Operations A} {v : Operations B}
    {R : A → B → Prop} (h : o.Relates v R) {d : NormalizedData A} {e : NormalizedData B}
    {a : List A} {b : List B} {anchor height U J : A} {anchor' height' U' J' : B}
    (hd1 : R d.a1 e.a1) (hd2 : R d.a2 e.a2) (hd3 : R d.a3 e.a3)
    (hb1 : R d.b1 e.b1) (hb2 : R d.b2 e.b2) (hv : List.Forall₂ R a b)
    (hanchor : R anchor anchor') (hheight : R height height') (hU : R U U') (hJ : R J J')
    (k : Fin 4) (power : ℕ) :
    List.Forall₂ R (chartTerms o d a k anchor height power U J)
      (chartTerms v e b k anchor' height' power U' J') := by
  have hc := chartCoefficients_rel h hd1 hd2 hd3 hb1 hb2 hv hanchor hheight k power
  have hshift := h.shiftedQuartic hc hU
  have hg (i : ℕ) := h.getD hshift (h.integer 0) i
  unfold chartTerms
  exact .cons (h.mul hJ (hg 0))
    (.cons (h.add (h.integer 1) (h.neg (h.mul hJ (hg 1))))
      (.cons (h.mul hJ (hg 2)) (.cons (h.mul hJ (hg 3)) (.cons (h.mul hJ (hg 4)) .nil))))


end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
