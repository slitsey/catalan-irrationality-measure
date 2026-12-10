module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.ContinuousRootIdentification
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootFamily
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop

theorem identified_quartic_corrected_error {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (A B C D E U J f : X → ℂ) (r small ε : ℝ)
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hD : Continuous D) (hE : Continuous E) (hU : Continuous U) (hf : Continuous f)
    (hr : 0≤r) (hBn : ∀ x,B x≠0)
    (hbound : ∀ x,2*‖C x‖*r+3*‖D x‖*r^2+4*‖E x‖*r^3≤(1/2 : ℝ)*‖B x‖)
    (hres : ∀ x,‖A x/B x‖<(1/2 : ℝ)*r)
    (hsmall : ∀ x,‖A x/B x‖<(1/2 : ℝ)*small)
    (hcorrection : ∀ x u,‖u‖ ≤ small →
      A x+B x*u+C x*u^2+D x*u^3+E x*u^4=0 → ‖u+J x*A x‖≤ε)
    (hroot : ∀ x,A x+B x*(f x-U x)+C x*(f x-U x)^2+
      D x*(f x-U x)^3+E x*(f x-U x)^4=0)
    (x₀ : X) (hstart : ‖f x₀-U x₀‖≤r) :
    ∀ x,‖f x-(U x-J x*A x)‖≤ε := by
  obtain ⟨e,he,hesize,hezero,heerror,heunique⟩ := continuous_quartic_correction
    A B C D E r (1/2 : NNReal) hA hB hC hD hE hr hBn (by norm_num)
    (by simpa using hbound) (by intro x; norm_num; have hh := hres x; norm_num at hh; exact hh.le)
  have hstrict (x : X) : ‖e x‖<r := by
    have hh := heerror x
    have hb := hres x
    norm_num at hh hb
    linarith
  have hsame : f=(fun x => U x+e x) := by
    apply continuous_root_identification hU hf (hU.add he)
      (P := fun x y => A x+B x*(y-U x)+C x*(y-U x)^2+
        D x*(y-U x)^3+E x*(y-U x)^4=0)
      (fun x => by simpa only [Pi.add_apply,add_sub_cancel_left] using hstrict x)
      (fun x y hy hyr => by
        have hh := heunique x (y-U x) hy hyr
        change y=U x+e x
        linear_combination hh)
      hroot x₀
    have hh := heunique x₀ (f x₀-U x₀) hstart (hroot x₀)
    change f x₀=U x₀+e x₀
    linear_combination hh
  intro x
  have hs : ‖e x‖ ≤ small := by
    have hh := heerror x
    have hb := hsmall x
    norm_num at hh hb
    linarith
  have hc := hcorrection x (e x) hs (hezero x)
  rw [congrFun hsame x]
  convert hc using 1 <;> congr 1 <;> ring

#print axioms identified_quartic_corrected_error
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
