module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.SharpOperations
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ArithmeticMeaning
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

noncomputable def realizes_centreNormalize {n : ℕ} {bases : Powers} {width scale : ℕ} {p : Jet}
    {f : (Fin n → ℝ) → ℂ → ℂ}
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d) (hs : 0<scale)
    (hp : p.Realizes n bases width scale f) :
    (centreNormalize bases width scale p).Realizes n bases width scale f := by
  by_cases ht : p.centre.stateCheck width=true
  · rw [centreNormalize,if_pos ht]
    refine ⟨hp.centreFunction,hp.firstFunction,hp.firstPoly,hp.first_eq,hp.centre_enc,hp.first_enc,?_,
      hp.linear_bound,hp.remainder_bound⟩
    exact fun z hz => hp.centre_enc.norm_le_massUpper (Powers.value_pos bases _ ha hb hc hd) hs ht z hz
  · rw [centreNormalize,if_neg ht]
    exact hp

noncomputable def realizes_selectedNormalize {n : ℕ} {bases : Powers} {width scale limit : ℕ} {p : Jet}
    {f : (Fin n → ℝ) → ℂ → ℂ}
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d) (hs : 0<scale)
    (hp : p.Realizes n bases width scale f) :
    (selectedNormalize bases width scale limit p).Realizes n bases width scale f := by
  unfold selectedNormalize
  split_ifs
  · exact hp.normalize ha hb hc hd hs
  · exact realizes_centreNormalize ha hb hc hd hs hp

theorem sharpOperations_relates (n : ℕ) (bases : Powers) (width scale limit : ℕ)
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d) (ha2 : bases.a=2)
    (hs : 0<scale) :
    (sharpOperations n bases width scale limit).Relates (parameterOperations n bases)
      (fun p f => Nonempty (p.Realizes n bases width scale f)) where
  constant := (jetOperations_relates n bases width scale ha hb hc hd ha2 hs).constant
  add := by
    rintro _ _ _ _ ⟨hp⟩ ⟨hq⟩
    exact ⟨realizes_selectedNormalize ha hb hc hd hs (hp.add ha hb hc hd hq)⟩
  neg := by
    rintro _ _ ⟨hp⟩
    exact ⟨hp.neg⟩
  mul := by
    rintro _ _ _ _ ⟨hp⟩ ⟨hq⟩
    exact ⟨realizes_selectedNormalize ha hb hc hd hs (hp.mul ha hb hc hd hs hq)⟩
  coordinate := (jetOperations_relates n bases width scale ha hb hc hd ha2 hs).coordinate
  normalize := by
    rintro _ _ ⟨hp⟩
    exact ⟨hp.normalize ha hb hc hd hs⟩

#print axioms sharpOperations_relates
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
