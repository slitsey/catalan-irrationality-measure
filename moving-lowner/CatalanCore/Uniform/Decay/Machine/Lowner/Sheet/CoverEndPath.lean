module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CoverEndCircle
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CoverEndRadius
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex Filter Topology Metric
open CatalanCore.Uniform.Decay.Machine.Lowner
 theorem radial_circle_off_arc (L : AnalyticLeg) {J a t r : ℝ}
    (ht : t ∈ Icc a 1) (hr : ‖L.γ (t:ℂ)-(J:ℂ)‖=r)
    (hanti : StrictAntiOn (fun s : ℝ => Complex.normSq (L.γ (s:ℂ)-(J:ℂ))) (Icc a 1))
    (hfar : ∀ s ∈ Icc (0:ℝ) 1, s≤a → r<‖L.γ (s:ℂ)-(J:ℂ)‖)
    {z : ℂ} (hz : ‖z-(J:ℂ)‖=r) (hne : z ≠ L.γ (t:ℂ)) : z ∉ L.range := by
  rintro ⟨s,hs,he⟩
  change L.γ (s:ℂ)=z at he
  have hsa : a<s := by
    by_contra hn
    have hh := hfar s hs (le_of_not_gt hn)
    rw [he,hz] at hh
    exact lt_irrefl _ hh
  have heq : Complex.normSq (L.γ (s:ℂ)-(J:ℂ))=Complex.normSq (L.γ (t:ℂ)-(J:ℂ)) := by
    rw [←Complex.sq_norm,←Complex.sq_norm,he,hz,hr]
  have hst := hanti.injOn ⟨hsa.le,hs.2⟩ ht heq
  exact hne (he.symm.trans (by rw [hst]))

 theorem q_differentiableAt_of_slit (L : AnalyticLeg) (J : ℝ) {z : ℂ}
    (hz : z ∉ L.range) (hslit : z-(J:ℂ) ∈ slitPlane) : DifferentiableAt ℂ (q L J) z := by
  have hd := (Complex.differentiableAt_sqrt hslit).comp z (differentiableAt_id.sub_const (J:ℂ))
  have he := ((arcLog_differentiableAt L hz).neg.div_const (2:ℂ)).cexp
  exact hd.mul he

 theorem q_raw_along_path (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1=(J:ℂ))
    (hup : ∀ t ∈ Ico (0:ℝ) 1, 0<(L.γ (t:ℂ)).im)
    {D : Set ℝ} (hD : IsPreconnected D) (h0 : (0:ℝ) ∈ D) {p : ℝ → ℂ}
    (hp : ContinuousOn p D) (hoff : ∀ s ∈ D, p s ∉ L.range)
    (hsJ : ∀ s ∈ D, p s-(J:ℂ) ∈ slitPlane)
    (hsa : ∀ s ∈ D, p s-L.γ 0 ∈ slitPlane)
    {x : ℝ} (hstart : p 0=(x:ℂ)) (hx : J<x) :
    ∀ s ∈ D, q L J (p s)=Complex.sqrt (p s-L.γ 0) := by
  let R : ℝ → ℂ := fun s => q L J (p s)/Complex.sqrt (p s-L.γ 0)
  have hn s (hs : s ∈ D) : Complex.sqrt (p s-L.γ 0) ≠ 0 := by
    intro hh
    have hh' := sqrt_square (p s-L.γ 0)
    rw [hh,zero_pow (by norm_num : (2:ℕ)≠0)] at hh'
    exact slitPlane_ne_zero (hsa s hs) hh'.symm
  have hc : ContinuousOn R D := by
    intro s hs
    apply ContinuousWithinAt.div
    · exact (q_differentiableAt_of_slit L J (hoff s hs) (hsJ s hs)).continuousAt.comp_continuousWithinAt (hp s hs)
    · have hsub : ContinuousWithinAt (fun x : ℝ => p x-L.γ 0) D s := by
        rw [show (fun x : ℝ => p x-L.γ 0)=p-(fun _ => L.γ 0) from by funext x; rfl]
        exact (hp s hs).sub continuousWithinAt_const
      exact (Complex.differentiableAt_sqrt (hsa s hs)).continuousAt.comp_continuousWithinAt
        (f := fun x : ℝ => p x-L.γ 0) hsub
    · exact hn s hs
  have hpow : ∀ s ∈ D, R s^2=(1:ℂ) := by
    intro s hs
    dsimp only [R]
    rw [div_pow,q_square L hJ (hoff s hs),sqrt_square]
    exact div_self (slitPlane_ne_zero (hsa s hs))
  have hconstant := BandArc.root_constant (by norm_num : (2:ℕ)≠0) hD hc hpow
  have hR0 : R 0=1 := by
    dsimp only [R]
    rw [hstart,q_real_right L hJ hup hx]
    exact div_self (by rw [←hstart]; exact hn 0 h0)
  intro s hs
  have he := hconstant ⟨s,hs,rfl⟩ ⟨0,h0,rfl⟩
  rw [hR0] at he
  exact (div_eq_one_iff_eq (hn s hs)).mp he
#print axioms radial_circle_off_arc
#print axioms q_raw_along_path
end CatalanCore.Uniform.Decay.Machine.LownerSheet


