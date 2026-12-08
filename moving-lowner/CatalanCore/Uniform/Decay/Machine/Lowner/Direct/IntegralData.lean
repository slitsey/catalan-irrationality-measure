module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralCoefficients
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Operations
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Complex
 def symmetryCheck (p : ℕ) (c : Fin (2*p+1)→ℤ×ℤ) : Bool := decide (∀i,c i.rev=c i)
 theorem symmetryCheck_sound {p : ℕ} {c : Fin (2*p+1)→ℤ×ℤ}
    (h : symmetryCheck p c=true) : ∀i,c i.rev=c i := of_decide_eq_true h
 def laurentMatchCheck (p q : Laurent) : Bool := decide ((p.sub q).mass=0)
 theorem laurentMatchCheck_sound {p q : Laurent} (h : laurentMatchCheck p q=true)
    (u : ℂ) (hu : ‖u‖=1) : p.eval u=q.eval u := by
  have hz : (p.sub q).mass=0 := of_decide_eq_true h
  have hb := (p.sub q).eval_bound u hu
  have hu0 : u≠0 := by intro he; simpa [he] using hu
  rw [Laurent.sub_eval p q u hu0,hz,Rat.cast_zero] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
 def laurentWeight (h : ℚ) (k : ℤ) : ℚ :=
  h/2*((1+(-1:ℚ)^k.natAbs)/(1-(k.natAbs:ℚ)^2))
 def coefficientIntegral (p bits : ℕ) (c : Fin (2*p+1)→ℤ×ℤ) (h : ℚ) : ℚ×ℚ :=
  (∑i,((c i).1:ℚ)/(2^bits:ℚ)*laurentWeight h ((i.val:ℤ)-(p:ℤ)),
   ∑i,((c i).2:ℚ)/(2^bits:ℚ)*laurentWeight h ((i.val:ℤ)-(p:ℤ)))
 noncomputable def rationalComplex (z : ℚ×ℚ) : ℂ := (z.1:ℂ)+(z.2:ℂ)*I
 theorem integral_coefficientCurve (p bits : ℕ) (c : Fin (2*p+1)→ℤ×ℤ) (a h : ℚ) (hh : h≠0) :
    (∫t in (a:ℝ)..((a+h:ℚ):ℝ),symmetricCurve p (fun i=>scaledCoefficient bits (c i)) (a:ℝ) (h:ℝ) t)=
      rationalComplex (coefficientIntegral p bits c h) := by
  have hh' : (h:ℝ)≠0 := Rat.cast_ne_zero.mpr hh
  rw [Rat.cast_add,integral_symmetricCurve p _ (a:ℝ) (h:ℝ) hh']
  simp only [rationalComplex,coefficientIntegral,Rat.cast_sum,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only [scaledCoefficient,laurentWeight]
  push_cast
  ring
 theorem symmetricCurve_continuous (p : ℕ) (c : Fin (2*p+1)→ℂ) (a h : ℝ) :
    Continuous (symmetricCurve p c a h) := by
  apply continuous_finsetSum
  intro i hi
  exact continuous_const.mul (Complex.continuous_ofReal.comp
    ((Polynomial.Chebyshev.T ℝ (((i.val:ℤ)-(p:ℤ)).natAbs:ℤ)).continuous.comp
      ((continuous_id.sub continuous_const).const_mul 2 |>.div_const h |>.sub continuous_const)))
 noncomputable def coefficientCurve (p bits : ℕ) (c : Fin (2*p+1)→ℤ×ℤ) (a h : ℚ) (t : ℝ) : ℂ :=
  symmetricCurve p (fun i=>scaledCoefficient bits (c i)) (a:ℝ) (h:ℝ) t
 theorem coefficientCurve_continuous (p bits : ℕ) (c : Fin (2*p+1)→ℤ×ℤ) (a h : ℚ) :
    Continuous (coefficientCurve p bits c a h) := symmetricCurve_continuous p _ _ _
 theorem coefficientCurve_coordinate (p bits : ℕ) (c : Fin (2*p+1)→ℤ×ℤ)
    (hc : symmetryCheck p c=true) (a h : ℚ) (hh : h≠0) (t : ℝ) (u : ℂ) (hu : ‖u‖=1)
    (he : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4) :
    (symmetricLaurent p bits c).eval u=coefficientCurve p bits c a h t := by
  apply symmetricLaurent_coordinate p bits c (symmetryCheck_sound hc) (a:ℝ) (h:ℝ) t (Rat.cast_ne_zero.mpr hh) u
    (by intro hz; simpa [hz] using hu)
  simpa only [Complex.ofReal_ratCast] using he
#print axioms symmetryCheck_sound
#print axioms laurentMatchCheck_sound
#print axioms integral_coefficientCurve
#print axioms symmetricCurve_continuous
#print axioms coefficientCurve_continuous
#print axioms coefficientCurve_coordinate
end CatalanCore.Uniform.Decay.Machine.Direct
