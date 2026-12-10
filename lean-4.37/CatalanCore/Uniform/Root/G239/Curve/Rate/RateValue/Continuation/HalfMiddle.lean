module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.HalfRoots
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.MidpointMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.MiddleDisc
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open Set Complex
open scoped BigOperators

theorem halfValues_middle_first (t : NodeParameter) (i : Fin 3) :
    ‖halfPhysical (halfValues t) i.castSucc (1/2)-halfMiddleCentre i.castSucc‖≤1/4000000 := by
  have hh := (halfModel t i).middle_error
  have hn : ‖((1/2:ℝ):ℂ)^(2*1)‖/1000000=(1/4000000:ℝ) := by norm_num
  rw [hn] at hh
  change ‖halfPhysical (halfValues t) i.castSucc (1/2)-halfPhysical halfApprox i.castSucc (1/2)‖≤_
  rw [halfPhysical_primary,halfPhysical_primary]
  exact hh

theorem halfValues_middle_disc (t : NodeParameter) (k : Fin 4) :
    ‖halfPhysical (halfValues t) k (1/2)-halfMiddleCentre k‖≤1/1000000 := by
  refine Fin.lastCases ?_ (fun i => ?_) k
  · change ‖halfPhysical (halfValues t) 3 (1/2)-halfPhysical halfApprox 3 (1/2)‖≤_
    have he : halfPhysical (halfValues t) 3 (1/2)-halfPhysical halfApprox 3 (1/2)=
        -(∑ i : Fin 3, (halfPhysical (halfValues t) i.castSucc (1/2)-halfPhysical halfApprox i.castSucc (1/2))) := by
      rw [halfPhysical_last,halfPhysical_last,Finset.sum_sub_distrib]
      ring
    rw [he,norm_neg]
    calc
      _≤∑ i : Fin 3, ‖halfPhysical (halfValues t) i.castSucc (1/2)-halfPhysical halfApprox i.castSucc (1/2)‖ := norm_sum_le _ _
      _≤∑ _i : Fin 3, (1/4000000:ℝ) := Finset.sum_le_sum (fun i _ => halfValues_middle_first t i)
      _≤1/1000000 := by norm_num
  · exact (halfValues_middle_first t i).trans (by norm_num)

theorem halfValues_middle_unique (t : NodeParameter) (k : Fin 4) (y : ℂ)
    (hy : (familyData t).G y ((1/2:ℂ)+5/4*Complex.I)=0)
    (hclose : ‖y-halfMiddleCentre k‖≤1/1000000) :
    y=halfPhysical (halfValues t) k (1/2) := by
  have hz : infinityPath (1/2) (5/4) 1 (1/2)=(1/2:ℂ)+5/4*Complex.I := by
    norm_num [infinityPath]
    ring
  have hr : (familyData t).G y (infinityPath (1/2) (5/4) 1 (1/2))=0 := by rw [hz]; exact hy
  revert hclose
  refine Fin.lastCases ?_ (fun i => ?_) k
  · intro hclose
    rw [show Fin.last 3=(3:Fin 4) by decide] at hclose ⊢
    obtain ⟨j,hj⟩ := (halfValues_complete t (1/2) (by constructor <;> norm_num)).2.2 y hr
    have hc : j=3 ∨ ∃ i : Fin 3, j=i.castSucc := by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · exact Or.inl rfl
      · exact Or.inr ⟨i,rfl⟩
    rcases hc with rfl | ⟨i,rfl⟩
    · exact hj
    · exfalso
      have hn : ‖halfMiddleCentre 3-halfMiddleCentre i.castSucc‖≤1/1000000+1/4000000 := by
        calc
          _=‖(halfMiddleCentre 3-y)+(y-halfMiddleCentre i.castSucc)‖ := by congr 1; ring
          _≤‖halfMiddleCentre 3-y‖+‖y-halfMiddleCentre i.castSucc‖ := norm_add_le _ _
          _≤_ := add_le_add (by rw [norm_sub_rev]; exact hclose) (by rw [hj]; exact halfValues_middle_first t i)
      linarith [half_middle_fourth_separated i]
  · intro hclose
    rw [halfPhysical_primary]
    apply (halfModel t i).middle_unique (by norm_num) (by norm_num) (by norm_num) y hr
    change ‖y-halfPhysical halfApprox i.castSucc (1/2)‖≤1/1000000 at hclose
    rw [halfPhysical_primary] at hclose
    exact hclose

#print axioms halfValues_middle_unique
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
