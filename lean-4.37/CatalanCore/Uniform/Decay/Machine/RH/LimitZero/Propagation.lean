module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Basic
public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Nonzero

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open Filter Topology Set

/-- Proportionality on one half-plane passes through an interval to the exchanged
sheet on the other half-plane. -/
theorem jump_proportional_iff (e : Ends) (v : ℤ)
    (w w' : Fin 9 → Fin 4 → ℂ → ℂ) (f f' : Fin 4 → ℂ → ℂ)
    (u : Fin 9 → Fin 4 → ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hu : ∀ I k, u I k ≠ 0) (hw' : ∀ I k z, w' I k z = u I k * w I k z)
    (hf : e.LimitRow v w f) (hf' : e.LimitRow v w' f') (I : Fin 9) (k : Fin 4) :
    (∃ a : ℂ, ∀ z : ℂ, 0 < z.im → f k z = a * f' k z) ↔
      (∃ b : ℂ, ∀ z : ℂ, z.im < 0 → f (Ends.sheet I k) z = b * f' (Ends.sheet I k) z) := by
  obtain ⟨x, hx⟩ := interval_nonempty e I
  obtain ⟨F, hF, hFeq⟩ := hf.jump I x hx k
  obtain ⟨G, hG, hGeq⟩ := hf'.jump I x hx k
  have hcu : (x : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by simp [Complex.closure_setOfPred_lt_im]
  have hcl : (x : ℂ) ∈ closure {z : ℂ | z.im < 0} := by simp [Complex.closure_setOfPred_im_lt]
  constructor
  · rintro ⟨a, ha⟩
    have hFG : F =ᶠ[𝓝 (x : ℂ)] (fun z => a * G z) := by
      apply analyticAt_eventuallyEq_of_above hF (analyticAt_const.mul hG)
      filter_upwards [hFeq, hGeq] with z hz hz' hzpos
      change F z = a * G z
      rw [← hz.1 hzpos, ← hz'.1 hzpos]
      exact ha z hzpos
    have hd : DifferentiableOn ℂ (fun z => f (Ends.sheet I k) z - (a * u I k) * f' (Ends.sheet I k) z) {z | z.im < 0} :=
      ((hf.holo _).mono (fun _ hz => ne_of_lt hz)).sub
        (((hf'.holo _).mono (fun _ hz => ne_of_lt hz)).const_mul (a * u I k))
    have hzero : EqOn (fun z => f (Ends.sheet I k) z - (a * u I k) * f' (Ends.sheet I k) z) 0 {z | z.im < 0} := by
      apply eqOn_zero_of_eventually_at_closure (isOpen_lt Complex.continuous_im continuous_const)
        (convex_halfSpace_im_lt 0).isPreconnected hcl hd
      filter_upwards [hFeq, hGeq, hFG, (hw I x hx k).1.continuousAt.eventually_ne (hw I x hx k).2] with z hz hz' hzFG hzW hzneg
      have heq : (f (Ends.sheet I k) z - (a * u I k) * f' (Ends.sheet I k) z) * w I k z = 0 := by
        calc
          _ = f (Ends.sheet I k) z * w I k z - a * (f' (Ends.sheet I k) z * w' I k z) := by rw [hw']; ring
          _ = F z - a * G z := by rw [hz.2 hzneg, hz'.2 hzneg]
          _ = 0 := by rw [hzFG]; ring
      exact (mul_eq_zero.mp heq).resolve_right hzW
    exact ⟨a * u I k, fun z hz => sub_eq_zero.mp (hzero hz)⟩
  · rintro ⟨b, hb⟩
    have hFG : F =ᶠ[𝓝 (x : ℂ)] (fun z => (b / u I k) * G z) := by
      apply analyticAt_eventuallyEq_of_closure hF (analyticAt_const.mul hG) hcl (by simp)
      filter_upwards [hFeq, hGeq] with z hz hz' hzneg
      change F z = (b / u I k) * G z
      rw [← hz.2 hzneg, ← hz'.2 hzneg, hb z hzneg, hw']
      field_simp [hu I k]
    have hd : DifferentiableOn ℂ (fun z => f k z - (b / u I k) * f' k z) {z | 0 < z.im} :=
      ((hf.holo k).mono (fun _ hz => ne_of_gt hz)).sub
        (((hf'.holo k).mono (fun _ hz => ne_of_gt hz)).const_mul (b / u I k))
    have hzero : EqOn (fun z => f k z - (b / u I k) * f' k z) 0 {z | 0 < z.im} := by
      apply eqOn_zero_of_eventually_at_closure (isOpen_lt continuous_const Complex.continuous_im)
        (convex_halfSpace_im_gt 0).isPreconnected hcu hd
      filter_upwards [hFeq, hGeq, hFG] with z hz hz' hzFG hzpos
      change f k z - (b / u I k) * f' k z = 0
      rw [hz.1 hzpos, hz'.1 hzpos, hzFG]
      ring
    exact ⟨b / u I k, fun z hz => sub_eq_zero.mp (hzero hz)⟩

/-- A constant ratio on one sheet propagates to all sheets in both half-planes. -/
theorem exists_constant_ratios_of_one (e : Ends) (v : ℤ)
    (w w' : Fin 9 → Fin 4 → ℂ → ℂ) (f f' : Fin 4 → ℂ → ℂ)
    (u : Fin 9 → Fin 4 → ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hu : ∀ I k, u I k ≠ 0) (hw' : ∀ I k z, w' I k z = u I k * w I k z)
    (hf : e.LimitRow v w f) (hf' : e.LimitRow v w' f')
    (h : ∃ k a, ∀ z : ℂ, 0 < z.im → f k z = a * f' k z) :
    ∃ a b : Fin 4 → ℂ,
      (∀ k z, 0 < z.im → f k z = a k * f' k z) ∧
      (∀ k z, z.im < 0 → f k z = b k * f' k z) := by
  classical
  let P : Fin 4 → Prop := fun k => ∃ a : ℂ, ∀ z : ℂ, 0 < z.im → f k z = a * f' k z
  have hsame (k : Fin 4) : P k ↔ (∃ b : ℂ, ∀ z : ℂ, z.im < 0 → f k z = b * f' k z) := by
    simpa only [Ends.sheet, Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.Perm.one_apply] using
      jump_proportional_iff e v w w' f f' u hw hu hw' hf hf' 0 k
  have hperm (I : Fin 9) (k : Fin 4) : P k ↔ P (Ends.sheet I k) :=
    (jump_proportional_iff e v w w' f f' u hw hu hw' hf hf' I k).trans (hsame _).symm
  have hbase : P 0 := by
    by_contra hn
    have hnone := sheet_connected (fun k => ¬P k) (fun I k => not_congr (hperm I k)) hn
    obtain ⟨k, hk⟩ := h
    exact hnone k hk
  have hall := sheet_connected P hperm hbase
  have hlower : ∀ k, ∃ b : ℂ, ∀ z : ℂ, z.im < 0 → f k z = b * f' k z :=
    fun k => (hsame k).mp (hall k)
  choose a ha using hall
  choose b hb using hlower
  exact ⟨a, b, ha, hb⟩

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero


