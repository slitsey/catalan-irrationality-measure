module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralPartition
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralCoordinates
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralData
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Check
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Complex Set MeasureTheory
/-- The direct Boolean residual checker plus the function-level enclosures
imply the integral disk, including the geometric enclosure radius. -/
theorem integral_from_balls {a h delta : ℚ} {t₀ σ : ℝ} {K D R S v g : ℝ→ℂ}
    (hh : 0<h) (hσ : σ=1 ∨ σ= -1)
    (hK : ContinuousOn K (Icc (a:ℝ) ((a+h:ℚ):ℝ)))
    (hD : ContinuousOn D (Icc (a:ℝ) ((a+h:ℚ):ℝ)))
    (hR : ContinuousOn R (Icc (a:ℝ) ((a+h:ℚ):ℝ)))
    (hv : ContinuousOn v (Icc (a:ℝ) ((a+h:ℚ):ℝ)))
    (hsquare : ∀t∈Icc (a:ℝ) ((a+h:ℚ):ℝ),(R t)^2=S t)
    (V : Laurent) (Db Sb Kv : Ball)
    (hDb : Db.Encloses a h D) (hSb : Sb.Encloses a h S)
    (hKv : Kv.Encloses a h (fun t=>K t*v t))
    (hV : ∀t∈Icc (a:ℝ) ((a+h:ℚ):ℝ),∀u:ℂ,‖u‖=1→
      (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4→V.eval u=v t)
    (hg : ∀t∈Icc (a:ℝ) ((a+h:ℚ):ℝ),∀u:ℂ,‖u‖=1→
      (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4→Kv.eval u=g t)
    (checked : residualCheck V Db Sb delta=true)
    (ht₀ : t₀∈Icc (a:ℝ) ((a+h:ℚ):ℝ))
    (hsign : 0<σ*(v t₀*D t₀*R t₀).re)
    (hgint : IntervalIntegrable g volume (a:ℝ) ((a+h:ℚ):ℝ)) {c : ℂ}
    (hc : (∫t in (a:ℝ)..((a+h:ℚ):ℝ),g t)=c) :
    ‖(∫t in (a:ℝ)..((a+h:ℚ):ℝ),K t/(D t*R t))-(σ:ℂ)*c‖≤
      (h:ℝ)*((Kv.rad:ℝ)+(Kv.bound:ℝ)*(delta:ℝ)/(1-(delta:ℝ))) := by
  have hr := residualCheck_sound hDb hSb checked
  have hd : (delta:ℝ)<1 := by exact_mod_cast hr.2.1
  have hab : (a:ℝ)≤((a+h:ℚ):ℝ) := by exact_mod_cast (le_add_of_nonneg_right hh.le : a≤a+h)
  have hres : ∀t∈Icc (a:ℝ) ((a+h:ℚ):ℝ),‖1-(v t)^2*(D t)^2*S t‖≤(delta:ℝ) := by
    intro t ht
    obtain ⟨u,hu,he⟩ := unitCircle_representation (a:=(a:ℝ)) (h:=(h:ℝ)) (Rat.cast_pos.mpr hh)
      (by simpa only [Rat.cast_add] using ht)
    have he' : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4 := by simpa only [Complex.ofReal_ratCast] using he
    have hb := hr.2.2 t ht u hu he'
    rw [hV t ht u hu he'] at hb
    exact hb
  have hbound : ∀t∈Icc (a:ℝ) ((a+h:ℚ):ℝ),‖K t*v t‖≤(Kv.bound:ℝ) :=
    fun _ ht=>Ball.norm_le_piece hh hKv ht
  have happrox : ∀t∈Icc (a:ℝ) ((a+h:ℚ):ℝ),‖K t*v t-g t‖≤(Kv.rad:ℝ) := by
    intro t ht
    obtain ⟨u,hu,he⟩ := unitCircle_representation (a:=(a:ℝ)) (h:=(h:ℝ)) (Rat.cast_pos.mpr hh)
      (by simpa only [Rat.cast_add] using ht)
    have he' : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4 := by simpa only [Complex.ofReal_ratCast] using he
    have hb := hKv t ht u hu he'
    rw [hg t ht u hu he'] at hb
    exact hb
  have hp := piece_error_with_approximation hab hσ hd hK hD hR hv hsquare hres hbound ht₀ hsign hgint happrox hc
  simpa only [Rat.cast_add,add_sub_cancel_left] using hp
/-- Fully algebraic center integral: symmetry and a packed zero-mass match
replace the function-coordinate and center-integral premises. -/
theorem checked_symmetric_integral {a h delta : ℚ} {t₀ σ : ℝ} {K D R S : ℝ→ℂ}
    (hh : 0<h) (hσ : σ=1 ∨ σ= -1)
    (hK : ContinuousOn K (Icc (a:ℝ) ((a+h:ℚ):ℝ)))
    (hD : ContinuousOn D (Icc (a:ℝ) ((a+h:ℚ):ℝ)))
    (hR : ContinuousOn R (Icc (a:ℝ) ((a+h:ℚ):ℝ)))
    (hsquare : ∀t∈Icc (a:ℝ) ((a+h:ℚ):ℝ),(R t)^2=S t)
    (pv bv pg bg : ℕ) (cv : Fin (2*pv+1)→ℤ×ℤ) (cg : Fin (2*pg+1)→ℤ×ℤ)
    (Db Sb Kv : Ball) (hDb : Db.Encloses a h D) (hSb : Sb.Encloses a h S)
    (hKv : Kv.Encloses a h (fun t=>K t*coefficientCurve pv bv cv a h t))
    (hvsym : symmetryCheck pv cv=true) (hgsym : symmetryCheck pg cg=true)
    (hmatch : laurentMatchCheck Kv.poly (symmetricLaurent pg bg cg)=true)
    (checked : residualCheck (symmetricLaurent pv bv cv) Db Sb delta=true)
    (ht₀ : t₀∈Icc (a:ℝ) ((a+h:ℚ):ℝ))
    (hsign : 0<σ*(coefficientCurve pv bv cv a h t₀*D t₀*R t₀).re) :
    ‖(∫t in (a:ℝ)..((a+h:ℚ):ℝ),K t/(D t*R t))-
      (σ:ℂ)*rationalComplex (coefficientIntegral pg bg cg h)‖≤
      (h:ℝ)*((Kv.rad:ℝ)+(Kv.bound:ℝ)*(delta:ℝ)/(1-(delta:ℝ))) := by
  refine integral_from_balls hh hσ hK hD hR
    (coefficientCurve_continuous pv bv cv a h).continuousOn hsquare
    (symmetricLaurent pv bv cv) Db Sb Kv hDb hSb hKv ?_ ?_ checked ht₀ hsign
    ((coefficientCurve_continuous pg bg cg a h).intervalIntegrable (a:ℝ) ((a+h:ℚ):ℝ))
    (integral_coefficientCurve pg bg cg a h hh.ne')
  · intro t ht u hu he
    exact coefficientCurve_coordinate pv bv cv hvsym a h hh.ne' t u hu he
  · intro t ht u hu he
    change Kv.poly.eval u=coefficientCurve pg bg cg a h t
    rw [laurentMatchCheck_sound hmatch u hu]
    exact coefficientCurve_coordinate pg bg cg hgsym a h hh.ne' t u hu he
#print axioms integral_from_balls
#print axioms checked_symmetric_integral
end CatalanCore.Uniform.Decay.Machine.Direct
