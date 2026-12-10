module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.JetRepresentation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open scoped BigOperators

noncomputable def Jet.Realizes.normalize {n : ℕ} {bases : Powers} {width scale : ℕ} {p : Jet}
    {f : (Fin n → ℝ) → ℂ → ℂ}
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d) (hs : 0<scale)
    (hp : p.Realizes n bases width scale f) :
    (p.normalize bases width scale).Realizes n bases width scale f := by
  classical
  by_cases hcheck : (p.centre.stateCheck width && p.first.all (Poly.stateCheck width))=true
  · have hparts : p.centre.stateCheck width=true ∧ p.first.all (Poly.stateCheck width)=true := by
      simpa only [Bool.and_eq_true] using hcheck
    rw [Jet.normalize,if_pos hcheck]
    refine ⟨hp.centreFunction,hp.firstFunction,hp.firstPoly,?_,?_,hp.first_enc,?_,?_,?_⟩
    · simpa [Jet.normalize,hcheck] using hp.first_eq
    · simpa [Jet.normalize,hcheck] using hp.centre_enc
    · intro z hz
      exact hp.centre_enc.norm_le_massUpper (Powers.value_pos bases _ ha hb hc hd) hs hparts.1 z hz
    · intro z hz
      have hm : ∀ i, (hp.firstPoly i).stateCheck width=true := by
        intro i
        apply List.all_eq_true.mp hparts.2
        rw [hp.first_eq]
        exact List.mem_ofFn.mpr ⟨i,rfl⟩
      have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
        (hp.first_enc i).norm_le_massUpper (Powers.value_pos bases _ ha hb hc hd) hs (hm i) z hz)
      simpa [Jet.normalize,hcheck,hp.first_eq,List.map_ofFn,List.sum_ofFn,
        Function.comp_def,Nat.cast_sum,Finset.sum_div] using hh
    · exact hp.remainder_bound
  · simpa [Jet.normalize,hcheck] using hp

theorem Jet.Realizes.norm_le_fineBound {n : ℕ} {bases : Powers} {width scale : ℕ} {p : Jet}
    {f : (Fin n → ℝ) → ℂ → ℂ}
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d) (hs : 0<scale)
    (hp : p.Realizes n bases width scale f) (hcheck : p.fineCheck width=true)
    (η : Fin n → ℝ) (hη : ∀ i, |η i|≤1) (z : ℂ) (hz : ‖z‖=1) :
    ‖f η z‖≤(p.fineBound bases width scale:ℝ)/(scale:ℝ) := by
  have hn := hp.normalize ha hb hc hd hs
  have hh : (p.centre.stateCheck width && p.first.all (Poly.stateCheck width))=true := hcheck
  have hparts : p.centre.stateCheck width=true ∧ p.first.all (Poly.stateCheck width)=true := by
    simpa only [Bool.and_eq_true] using hh
  have hcentre : p.centre.stateCheck width=true := hparts.1
  have hcoarse : (p.normalize bases width scale).coarseCheck width=true := by
    simpa only [Jet.normalize,hh,↓reduceIte,Jet.coarseCheck] using hcentre
  have hden : 0<(p.normalize bases width scale).centre.denominator.value bases :=
    Powers.value_pos bases _ ha hb hc hd
  have hbnd := hn.norm_le_coarseBound hs hden hcoarse η hη z hz
  simpa only [Jet.normalize,hh,↓reduceIte,Jet.coarseBound,Jet.fineBound] using hbnd

#print axioms Jet.Realizes.normalize
#print axioms Jet.Realizes.norm_le_fineBound
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
