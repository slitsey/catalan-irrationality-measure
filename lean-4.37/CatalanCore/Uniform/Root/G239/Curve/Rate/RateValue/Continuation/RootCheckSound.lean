module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.CheckedBounds
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.ChartModels
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootStrict
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem unitCheck_valid {n : ℕ} {bases : Powers} {width scale : ℕ}
    {d : NormalizedData Jet} {v : List Jet} {k : Fin 4} {a h : Poly} {power : ℕ}
    {U J : CatalanCore.Uniform.Decay.Machine.Direct.Kernel.Poly} {bs : Arithmetic.Thresholds}
    (hcheck : Arithmetic.unitCheck n bases width scale d v k a h power U J bs=true) :
    U.valid=true ∧ J.valid=true := by
  simp only [Arithmetic.unitCheck,Bool.and_eq_true] at hcheck
  exact ⟨hcheck.1.1.1.1.1.1.1.1,hcheck.1.1.1.1.1.1.1.2⟩

theorem unitCheck_root_bounds {n : ℕ} {bases : Powers} {width scale : ℕ}
    {d : NormalizedData Jet} {v : List Jet} {k : Fin 4} {a h : Poly} {power : ℕ}
    {U J : CatalanCore.Uniform.Decay.Machine.Direct.Kernel.Poly} {bs : Arithmetic.Thresholds}
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d)
    (hcheck : Arithmetic.unitCheck n bases width scale d v k a h power U J bs=true)
    (fs : List ((Fin n → ℝ) → ℂ → ℂ))
    (hm : List.Forall₂ (fun p f => Nonempty (p.Realizes n bases width scale f))
      (valuesList (Arithmetic.rootValues n bases width scale d v k a h power U J)) fs)
    (η : Fin n → ℝ) (hη : ∀ i, |η i|≤1) (z : ℂ) (hz : ‖z‖=1)
    (A B C D E K : ℂ)
    (he : fs.map (fun f => f η z)=[K*A,1-K*B,K*C,K*D,K*E]) :
    ‖K*A‖≤thresholdSum bs.residual ∧ ‖1-K*B‖≤thresholdSum bs.inverseDefect ∧
    ‖K*C‖≤thresholdSum bs.quadratic ∧ ‖K*D‖≤thresholdSum bs.cubic ∧
    ‖K*E‖≤thresholdSum bs.quartic := by
  have hp : U.valid=true ∧ J.valid=true ∧
      Arithmetic.jetCheck bases width (Arithmetic.rootValues n bases width scale d v k a h power U J).residual bs.residual=true ∧
      Arithmetic.jetCheck bases width (Arithmetic.rootValues n bases width scale d v k a h power U J).inverseDefect bs.inverseDefect=true ∧
      Arithmetic.jetCheck bases width (Arithmetic.rootValues n bases width scale d v k a h power U J).quadratic bs.quadratic=true ∧
      Arithmetic.jetCheck bases width (Arithmetic.rootValues n bases width scale d v k a h power U J).cubic bs.cubic=true ∧
      Arithmetic.jetCheck bases width (Arithmetic.rootValues n bases width scale d v k a h power U J).quartic bs.quartic=true := by
    have hh := hcheck
    simp only [Arithmetic.unitCheck,Bool.and_eq_true] at hh
    exact ⟨hh.1.1.1.1.1.1.1.1,hh.1.1.1.1.1.1.1.2,hh.1.1.1.1.1.1.2,
      hh.1.1.1.1.1.2,hh.1.1.1.1.2,hh.1.1.1.2,hh.1.1.2⟩
  dsimp only [valuesList] at hm
  cases hm with
  | cons h0 hm =>
    cases hm with
    | cons h1 hm =>
      cases hm with
      | cons h2 hm =>
        cases hm with
        | cons h3 hm =>
          cases hm with
          | cons h4 hm =>
            cases hm with
            | nil =>
              simp only [List.map_cons,List.map_nil,List.cons.injEq] at he
              obtain ⟨e0,e1,e2,e3,e4,_⟩ := he
              rw [← e0,← e1,← e2,← e3,← e4]
              exact ⟨jetCheck_sound h0.some ha hb hc hd hp.2.2.1 η hη z hz,
                jetCheck_sound h1.some ha hb hc hd hp.2.2.2.1 η hη z hz,
                jetCheck_sound h2.some ha hb hc hd hp.2.2.2.2.1 η hη z hz,
                jetCheck_sound h3.some ha hb hc hd hp.2.2.2.2.2.1 η hη z hz,
                jetCheck_sound h4.some ha hb hc hd hp.2.2.2.2.2.2 η hη z hz⟩

#print axioms unitCheck_root_bounds
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
