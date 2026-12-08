module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CanceledDifferential
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteLift
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteRadical
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoverValues

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactors
open Complex Set Polynomial CoverAux

/-- Finite algebraic identification of the factor format with the cover datum.
There is no differential or interval condition in this relation. -/
structure Matches (g : FiniteFactors) (d : Data) : Prop where
  xi : d.ξ=g.ξ
  eta : d.η=g.η
  amplitude : d.A=g.A
  roots : d.roots.Perm g.fullRoots
  poles : canceledDenominator d=branches g.fullPoles

 theorem Matches.projection {g : FiniteFactors} {d : Data} (hd : g.Matches d)
    (h : g.Valid) (m : ℕ) (t : ℝ) : d.z (g.liftedPath m t)=g.path m t := by
  simpa only [Data.z,liftedPath,hd.xi,hd.eta] using
    projection_coverLift g.ξ g.η (g.path m t) (ne_of_gt h.eta_pos)

 theorem Matches.radical {g : FiniteFactors} {d : Data} (hd : g.Matches d)
    (h : g.Valid) (k : ℕ) (hk : 0<k) {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) :
    reducedY d (g.liftedPath (2*k) t)=g.rawRadical k t := by
  rw [rawRadical_eq g k hk ht]
  unfold reducedY Data.realRoots
  rw [hd.amplitude,hd.eta,hd.projection h]
  rw [sqrt_real_nonneg g.A h.A_pos.le]
  exact congrArg₂ (fun u v : ℂ=>(Real.sqrt g.A : ℂ)*u*v)
    (tipRoot_coverLift g.ξ g.η _ (ne_of_gt h.eta_pos))
    ((hd.roots.map (fun r : ℝ=>Complex.sqrt (g.path (2*k) t-(r : ℂ)))).prod_eq)

 theorem Matches.denominator {g : FiniteFactors} {d : Data} (hd : g.Matches d)
    (h : g.Valid) (k : ℕ) (t : ℝ) :
    2*CoverAux.eval (canceledDenominator d) (d.z (g.liftedPath (2*k) t))=g.rawDenominator k t := by
  rw [hd.projection h,hd.poles,CoverAux.eval_branches,rawDenominator_eq]
  rfl

 theorem Matches.phase_pullback {g : FiniteFactors} {d : Data} (hd : g.Matches d)
    (h : g.Valid) (ha : d.Admissible) {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w)
    (k : ℕ) (hk : 0<k) {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) :
    deriv Θ (g.liftedPath (2*k) t)*deriv (g.liftedPath (2*k)) t=
      CoverAux.eval (canceledCritical d) (g.path (2*k) t)*
        deriv (g.path (2*k)) t/(g.rawDenominator k t*g.rawRadical k t) := by
  have hm : 0<2*k := by omega
  have hδ := (h.liftedPath_differentiableAt (2*k) hm ht).hasDerivAt
  have hup := h.liftedPath_upper (2*k) ht
  have he := cover_phase_canceled d ha hΘ hexp hup
  rw [hd.denominator h,hd.radical h k hk (Ioo_subset_Icc_self ht),hd.projection h] at he
  have hc := (hasDerivAt_projection d.ξ d.η hup).scomp t hδ
  have hz : (fun s=>d.z (g.liftedPath (2*k) s))=g.path (2*k) := funext (hd.projection h (2*k))
  change HasDerivAt (fun s=>d.z (g.liftedPath (2*k) s)) _ t at hc
  rw [hz] at hc
  have hc' := hc.deriv
  have hden := h.denominator_ne (2*k) hm (Ioo_subset_Icc_self ht)
  have hrad := h.radical_ne (2*k) hm (Ioo_subset_Icc_self ht)
  have ht0 : (t : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
  have ht1 : 1-(t : ℂ)≠0 := by exact_mod_cast (ne_of_gt (show 0<1-t by linarith [ht.2]))
  have hraw : g.rawDenominator k t*g.rawRadical k t≠0 :=
    mul_ne_zero (mul_ne_zero hden (pow_ne_zero _ ht1))
      (mul_ne_zero (mul_ne_zero ht0 (pow_ne_zero _ ht1)) hrad)
  apply (eq_div_iff hraw).mpr
  change deriv (g.path (2*k)) t=deriv (g.liftedPath (2*k)) t*zPrime d.η (g.liftedPath (2*k) t) at hc'
  change _ = CoverAux.eval (canceledCritical d) (g.path (2*k) t)*deriv (g.path (2*k)) t
  rw [hc']
  simp only [Primitive.projectionDerivative,zPrime] at he ⊢
  linear_combination deriv (g.liftedPath (2*k)) t*he

#print axioms Matches.phase_pullback
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactors
