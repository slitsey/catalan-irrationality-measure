module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealVariableJump
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealParameterRange
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ReflectedField
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex Metric
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
open scoped ComplexConjugate
noncomputable def realGapDensity (a b k : ℝ) : ℂ → ℂ :=
  fun τ => (((b-a:ℝ):ℂ)*(6*τ-6*τ^2))*(k:ℂ)
 theorem realGapDensity_hol (a b k : ℝ) : Differentiable ℂ (realGapDensity a b k) := by
  intro z
  change DifferentiableAt ℂ (fun τ : ℂ => (((b-a:ℝ):ℂ)*(6*τ-6*τ^2))*(k:ℂ)) z
  fun_prop
 theorem realGapDensity_ratio (a b k : ℝ) (hab : a<b) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    realGapDensity a b k (t:ℂ)/deriv (realSmoothLeg a b hab).γ (t:ℂ)=(k:ℂ) := by
  have hn := (realSmoothLeg a b hab).deriv_ne_zero t ht
  change (((b-a:ℝ):ℂ)*(6*(t:ℂ)-6*(t:ℂ)^2))*(k:ℂ)/_=_
  rw [show (realSmoothLeg a b hab).γ=realParameter a b from rfl,
    (realParameter_hasDerivAt a b (t:ℂ)).deriv] at hn ⊢
  exact mul_div_cancel_left₀ (k:ℂ) hn
private theorem realParameter_trace_inside (L : AnalyticLeg) (a b : ℝ) (hab : a<b)
    (hγ : L.γ=realParameter a b) (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
    (L.γ (s:ℂ)).im=0 ∧ (L.γ (s:ℂ)).re∈Ioo a b := by
  rw [hγ]
  exact realSmoothLeg_arc_real a b hab ⟨s,hs,rfl⟩
 theorem realSmooth_reflected_jump_variable (L : AnalyticLeg) (a b : ℝ) (hab : a<b)
    (hγ : L.γ=realParameter a b) {t : ℝ}
    (ht : t∈Ioo (0:ℝ) 1) {P E h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h L.W)
    (hE : AnalyticAt ℂ E (L.γ (t:ℂ)))
    (he : E =ᶠ[𝓝[upper] (L.γ (t:ℂ))] P)
    (hP : ∀ r∈Ioo a b,ContinuousWithinAt P upper (r:ℂ))
    (hratio : ∀ r∈Ioo (0:ℝ) 1,(h (r:ℂ)/deriv L.γ (r:ℂ)).im=0)
    (hIm : ∀ r∈Ioo (0:ℝ) 1,(P (L.γ (r:ℂ))).im=
      Real.pi*(1-(h (r:ℂ)/deriv L.γ (r:ℂ)).re)) :
    GJump L h (reflectedField P) t := by

  have hx := realParameter_trace_inside L a b hab hγ t ht
  have hreal : ((L.γ (t:ℂ)).re:ℂ)=L.γ (t:ℂ) := by
    apply Complex.ext <;> simp [hx.1]
  obtain ⟨U,hU,hxU,hEU,hagree⟩ := upper_germ_neighborhood hx.2
    (show AnalyticAt ℂ E (((L.γ (t:ℂ)).re:ℝ):ℂ) by rw [hreal]; exact hE)
    (by rw [hreal]; exact he) hP
  rw [hreal] at hxU
  have hγc : Continuous L.γ := by
    rw [hγ]
    change Continuous (fun z : ℂ => (a:ℂ)+((b-a:ℝ):ℂ)*(3*z^2-2*z^3))
    fun_prop
  have hdcont : Continuous (deriv L.γ) := by
    have heq : deriv L.γ=(fun z : ℂ => (((b-a:ℝ):ℂ)*(6*z-6*z^2))) :=
      funext (fun z => by rw [hγ]; exact (realParameter_hasDerivAt a b z).deriv)
    rw [heq]
    fun_prop
  have hgood : ∀ᶠ τ in 𝓝 (t:ℂ),
      L.γ τ ∈ U ∧ conj (L.γ τ) ∈ U ∧ τ.re∈Ioo (0:ℝ) 1 ∧ deriv L.γ τ≠0 ∧ τ∈L.W := by
    have hc : conj (L.γ (t:ℂ))=L.γ (t:ℂ) := by rw [←hreal]; simp
    have h₁ : ∀ᶠ τ in 𝓝 (t:ℂ), L.γ τ∈U := hγc.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)
    have h₂ : ∀ᶠ τ in 𝓝 (t:ℂ), conj (L.γ τ)∈U := (Complex.continuous_conj.comp hγc).continuousAt.preimage_mem_nhds (by change U∈𝓝 (conj (L.γ (t:ℂ))); rw [hc]; exact hU.mem_nhds hxU)
    have h₃ : ∀ᶠ τ in 𝓝 (t:ℂ), τ.re∈Ioo (0:ℝ) 1 := Complex.continuous_re.continuousAt.preimage_mem_nhds (by simpa using isOpen_Ioo.mem_nhds ht)
    have h₄ : ∀ᶠ τ in 𝓝 (t:ℂ), τ∈L.W := L.isOpen_W.mem_nhds (L.Icc_subset t (Ioo_subset_Icc_self ht))
    exact h₁.and (h₂.and (h₃.and ((hdcont.continuousAt.eventually_ne (L.deriv_ne_zero t ht)).and h₄)))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hgood
  let V := ball (t:ℂ) r
  apply real_leg_jump_of_extension L isOpen_ball (convex_ball _ _).isPreconnected
    (fun τ hτ => (hball hτ).2.2.2.2) (fun τ hτ => (hball hτ).2.2.2.1)
    hh hU hEU
    (by rintro z ⟨τ,hτ,rfl⟩; exact (hball hτ).1)
    (by rintro z ⟨τ,hτ,rfl⟩; exact (hball hτ).2.1) ht (mem_ball_self hr)
  · intro τ hτ hi
    have hip : 0<(L.γ τ).im := by rw [hγ]; exact realParameter_upper a b hab (hball hτ).2.2.1 hi
    rw [reflectedField_upper P hip.le,
      hagree _ (hball hτ).1 hip.le]
  · intro τ hτ hi
    have hip : (L.γ τ).im<0 := by rw [hγ]; exact realParameter_lower a b hab (hball hτ).2.2.1 hi
    rw [reflectedField_lower P hip]
    dsimp [conjugateFunction]
    rw [hagree _ (hball hτ).2.1 (by change 0≤ -(L.γ τ).im; linarith [hip])]
  · intro s hs hsV
    have hx := realParameter_trace_inside L a b hab hγ s hs
    apply Complex.ext <;> simp [hx.1]
  · intro s hs hsV
    exact hratio s hs
  · intro s hs hsV
    have hx := realParameter_trace_inside L a b hab hγ s hs
    rw [←hagree _ (hball hsV).1 (by rw [hx.1])]
    exact hIm s hs
 theorem realSmooth_reflected_jump (a b : ℝ) (hab : a<b) {k t : ℝ}
    (ht : t∈Ioo (0:ℝ) 1) {P E : ℂ → ℂ}
    (hE : AnalyticAt ℂ E ((realSmoothLeg a b hab).γ (t:ℂ)))
    (he : E =ᶠ[𝓝[upper] ((realSmoothLeg a b hab).γ (t:ℂ))] P)
    (hP : ∀ r∈Ioo a b,ContinuousWithinAt P upper (r:ℂ))
    (hIm : ∀ r∈Ioo a b,(P (r:ℂ)).im=Real.pi*(1-k)) :
    GJump (realSmoothLeg a b hab) (realGapDensity a b k) (reflectedField P) t := by
  apply realSmooth_reflected_jump_variable (realSmoothLeg a b hab) a b hab rfl ht (realGapDensity_hol a b k).differentiableOn hE he hP
  · intro s hs
    rw [realGapDensity_ratio a b k hab hs]
    exact ofReal_im k
  · intro s hs
    have hx := realSmoothLeg_arc_real a b hab
      (show (realSmoothLeg a b hab).γ (s:ℂ)∈(realSmoothLeg a b hab).arc from ⟨s,hs,rfl⟩)
    have hz : (((realSmoothLeg a b hab).γ (s:ℂ)).re:ℂ)=(realSmoothLeg a b hab).γ (s:ℂ) := by
      apply Complex.ext <;> simp [hx.1]
    rw [realGapDensity_ratio a b k hab hs,ofReal_re]
    simpa only [hz] using hIm _ hx.2
#print axioms realSmooth_reflected_jump_variable
#print axioms realSmooth_reflected_jump
end CatalanCore.Uniform.Decay.Machine.LownerSheet

