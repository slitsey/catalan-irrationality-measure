module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.SixEnds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.CurveExtension
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Placement
public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Model

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set CatalanMeasure.Parametric

def passiveSheet (k : Fin 6) (a : Fin 2) : Fin 4 :=
  (![ (![1,2,0,0,1,1] : Fin 6 → Fin 4) k,
       (![3,3,1,1,3,3] : Fin 6 → Fin 4) k] : Fin 2 → Fin 4) a

theorem passive_pole {P : Parameters} (C : Curve P) (k : Fin 6) (a : Fin 2) :
    PoleAt 0 (endpointCentre C k) (C.y (passiveSheet k a)) := by
  fin_cases k <;> fin_cases a <;> dsimp [endpointCentre, passiveSheet]
  · exact C.end_uL.2.1
  · exact C.end_uL.2.2
  · exact C.end_cb.2.1
  · exact C.end_cb.2.2
  · exact C.end_s₁.2.1
  · exact C.end_s₁.2.2
  · exact C.end_s₂.2.1
  · exact C.end_s₂.2.2
  · exact C.end_m₁.2.1
  · exact C.end_m₁.2.2
  · exact C.end_m₂.2.1
  · exact C.end_m₂.2.2

structure EndpointPhases {P : Parameters} (C : Curve P) (k : Fin 6) where
  f : ℂ → ℂ
  A : ℂ → ℂ
  G : ℂ → ℂ
  H : Fin 2 → ℂ → ℂ
  f_germ : AnalyticAt ℂ f (endpointCentre C k : ℂ)
  A_germ : AnalyticAt ℂ A (endpointCentre C k : ℂ)
  G_germ : AnalyticAt ℂ G (endpointCentre C k : ℂ)
  H_germ : ∀ a, AnalyticAt ℂ (H a) (endpointCentre C k : ℂ)
  f_centre : f (endpointCentre C k) = 0
  f_derivative : deriv f (endpointCentre C k) ≠ 0
  f_reflection : ∀ᶠ z in 𝓝 (endpointCentre C k : ℂ), f (star z) = star (f z)
  f_orientation : ∀ᶠ z in 𝓝 (endpointCentre C k : ℂ), 0 < z.im →
    if bandRight k then (f z).im < 0 else 0 < (f z).im
  airy_phase : ∀ᶠ z in 𝓝 (endpointCentre C k : ℂ), 0 < z.im →
    AiryProof.phase (f z) = (P.n0 : ℂ)/2*(C.g (activeFirst k) z-C.g (activeSecond k) z-A z)
  active_sum : ∀ᶠ z in 𝓝 (endpointCentre C k : ℂ), 0 ≤ z.im →
    C.g (activeFirst k) z+C.g (activeSecond k) z = G z
  passive_phase : ∀ a, ∀ᶠ z in 𝓝 (endpointCentre C k : ℂ), 0 ≤ z.im →
    C.g (passiveSheet k a) z = H a z
  A_centre : A (endpointCentre C k) =
    C.g (activeFirst k) (endpointCentre C k)-C.g (activeSecond k) (endpointCentre C k)
  phase_derivative : ∀ᶠ z in 𝓝 (endpointCentre C k : ℂ), 0 < z.im →
    HasDerivAt (fun w => C.g (activeFirst k) w-C.g (activeSecond k) w-A w)
      (C.y (activeFirst k) z-C.y (activeSecond k) z) z

set_option maxHeartbeats 600000 in
theorem endpoint_phase_data {P : Parameters} (hP : Admissible P) (C : Curve P) (k : Fin 6) :
    Nonempty (EndpointPhases C k) := by
  have hn : 0 < (P.n0 : ℝ) := Nat.cast_pos.mpr hP.1
  obtain ⟨A,f,hA,hAe,hf,hfe,hdf,hfs,hgd,hcoord⟩ :=
    six_airy_coordinates_reflection C k (div_pos hn (by norm_num : (0 : ℝ) < 2))
  obtain ⟨hem,he0,he1⟩ := endpointCentre_regular C k
  obtain ⟨G,hG,_,hGmatch⟩ := curve_pair_sum_extension C (activeFirst k) (activeSecond k)
    hem he0 he1 (endpointCentre_meet C k)
  have hex (a : Fin 2) := curve_spectator_extension C (passiveSheet k a) hem he0 he1 (passive_pole C k a)
  choose H hH hHe hHmatch using hex
  have hGclosed := upper_extension_closed
    ((C.g_cont (activeFirst k)).add (C.g_cont (activeSecond k))) hG hGmatch
  have hHclosed (a : Fin 2) := upper_extension_closed (C.g_cont (passiveSheet k a)) (hH a) (hHmatch a)
  refine ⟨⟨f,A,G,H,hf,hA,hG,hH,hfe,hdf,hfs,?_,?_,hGclosed,hHclosed,hAe,hgd⟩⟩
  · filter_upwards [hcoord] with z hz
    exact fun him => (hz him).1
  · filter_upwards [hcoord] with z hz
    intro him
    simpa only [AiryProof.phase, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat] using (hz him).2

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
