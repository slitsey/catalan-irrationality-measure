module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.EndDisc
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.PhaseSums
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RealRoots

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set CatalanMeasure.Parametric

theorem endpoint_gap_closure {P : Parameters} (C : Curve P) (k : Fin 6) :
    endpointCentre C k ∈ closure (C.interval (gapInterval k)) := by
  rw [Seams.interval_closure]
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := C.order
  fin_cases k <;> norm_num [endpointCentre,gapInterval] <;> linarith

theorem active_gap_sheet (k : Fin 6) (i : Fin 2) :
    Ends.sheet (gapInterval k) (![activeSecond k,activeFirst k] i) = ![activeSecond k,activeFirst k] i := by
  fin_cases k <;> fin_cases i <;> simp [Ends.sheet,gapInterval,activeSecond,activeFirst,Equiv.swap_apply_def]

theorem endpoint_gap_imaginary {P : Parameters} (C : Curve P) (k : Fin 6) (i : Fin 2) :
    2*Seams.imaginary C (![activeSecond k,activeFirst k] i) (endpointCentre C k) =
      Seams.sums (P.g0/P.n0) (Seams.imaginary C 2 ((1+C.m₁)/2)) (gapInterval k)
        (![activeSecond k,activeFirst k] i) := by
  have he := endpoint_gap_closure C k
  obtain ⟨x,hx⟩ := (show (closure (C.interval (gapInterval k))).Nonempty from ⟨_,he⟩).of_closure
  have hc := Seams.imaginary_pair_eq_closure C (gapInterval k) (![activeSecond k,activeFirst k] i)
    he (subset_closure hx)
  have hs := Seams.imaginary_sums C (gapInterval k) x hx (![activeSecond k,activeFirst k] i)
  rw [active_gap_sheet] at hc hs
  linarith

theorem endpoint_phase_imaginary {P : Parameters} (C : Curve P) (k : Fin 6) :
    (C.g (activeFirst k) (endpointCentre C k)-C.g (activeSecond k) (endpointCentre C k)).im =
      ![-Real.pi,
        Seams.imaginary C 2 ((1+C.m₁)/2)+2*(P.g0/P.n0 : ℝ)*(Real.pi-Seams.angle C.cb),
        -Seams.imaginary C 2 ((1+C.m₁)/2)-2*Real.pi,
        -Seams.imaginary C 2 ((1+C.m₁)/2),
        2*Seams.imaginary C 2 ((1+C.m₁)/2),0] k := by
  have h0 := endpoint_gap_imaginary C k 0
  have h1 := endpoint_gap_imaginary C k 1
  have haL := Seams.angle_negative_ray C.order.1
  have haR₁ := Seams.angle_positive_ray C.order.2.2.2.2.2.2.1
  have haR₂ := Seams.angle_positive_ray (C.order.2.2.2.2.2.2.1.trans C.order.2.2.2.2.2.2.2)
  fin_cases k <;>
    norm_num [Seams.imaginary,Seams.coefficient,Seams.sums,endpointCentre,activeSecond,activeFirst,gapInterval,
      haL,haR₁,haR₂] at h0 h1 ⊢ <;> nlinarith

theorem EndpointPhases.A_imaginary {P : Parameters} {C : Curve P} {k : Fin 6}
    (E : EndpointPhases C k) :
    (E.A (endpointCentre C k)).im =
      ![-Real.pi,
        Seams.imaginary C 2 ((1+C.m₁)/2)+2*(P.g0/P.n0 : ℝ)*(Real.pi-Seams.angle C.cb),
        -Seams.imaginary C 2 ((1+C.m₁)/2)-2*Real.pi,
        -Seams.imaginary C 2 ((1+C.m₁)/2),
        2*Seams.imaginary C 2 ((1+C.m₁)/2),0] k := by
  rw [E.A_centre]
  exact endpoint_phase_imaginary C k

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
