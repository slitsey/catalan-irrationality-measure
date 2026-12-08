module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FactorFormat
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityKernel

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactors
open Complex Set Polynomial CoverAux

noncomputable def numeratorOrder (d : Data) : ℕ := (distinctPoles d).card+d.roots.length/2
noncomputable def rootPower (d : Data) : ℕ := d.roots.length/2+1
noncomputable def phasePolynomial (d : Data) (m : ℕ) : Polynomial ℂ :=
  (fromData d).phaseNumerator m (numeratorOrder d) ((canceledCritical d).map (algebraMap ℝ ℂ))
noncomputable def levelPolynomial (d : Data) (m : ℕ) : Polynomial ℂ :=
  (fromData d).levelNumerator m (numeratorOrder d) ((canceledCritical d).map (algebraMap ℝ ℂ))

 theorem fromData_projection (d : Data) (h : d.Admissible) (m : ℕ) (t : ℝ) :
    d.z ((fromData d).liftedPath m t)=(fromData d).path m t := by
  exact projection_coverLift d.ξ d.η _ (ne_of_gt h.η_pos)

 theorem fromData_radical (d : Data) (h : d.Admissible) (m : ℕ) (hm : 0<m)
    (hr : Even d.roots.length) {t : ℝ} (ht : t∈Ico (0 : ℝ) 1) :
    reducedY d ((fromData d).liftedPath m t)=(fromData d).rawRadical m (rootPower d) t := by
  let g := fromData d
  have hD := compactDen_pos m ⟨ht.1,ht.2.le⟩ ht.2.ne
  have hDc := Complex.ofReal_ne_zero.mpr (ne_of_gt hD)
  have hlen : g.roots.length+2=2*rootPower d := by
    obtain ⟨n,hn⟩ := hr
    dsimp [g,fromData,rootPower]
    omega
  have hy : reducedY d (g.liftedPath m t)=Complex.sqrt (g.A : ℂ)*liftedRadical g.ξ g.η (g.path m t)*
      realRootProduct g.roots (g.path m t) := by
    unfold reducedY Data.realRoots
    rw [fromData_projection d h]
    change (Real.sqrt d.A : ℂ)*tipRoot d.η (coverLift d.ξ d.η (g.path m t))*realRootProduct d.roots (g.path m t)=
      Complex.sqrt (d.A : ℂ)*liftedRadical d.ξ d.η (g.path m t)*realRootProduct d.roots (g.path m t)
    rw [sqrt_real_nonneg d.A h.A_pos.le,tipRoot_coverLift d.ξ d.η _ (ne_of_gt h.η_pos)]
  rw [hy,rawRadical]
  apply (eq_div_iff (pow_ne_zero _ hDc)).mpr
  simpa only [mul_comm] using radical_path g m hm (rootPower d) hlen ht

 theorem fromData_denominator (d : Data) (h : d.Admissible) (m : ℕ) {t : ℝ}
    (hD : compactDen m t≠0) :
    2*CoverAux.eval (canceledDenominator d) (d.z ((fromData d).liftedPath m t))=(fromData d).rawDenominator m t := by
  rw [fromData_projection d h,canceledDenominator_allPoles,CoverAux.eval_branches,rawDenominator,
    denominator_path (fromData d) m hD]
  have hp : (compactDen m t : ℂ)^(fromData d).poles.length≠0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hD)
  exact (mul_div_cancel_left₀ _ hp).symm

 theorem fromData_phase_pullback (d : Data) (h : d.Admissible) {Θ : ℂ→ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w)
    (m : ℕ) (hm : 0<m) (hr : Even d.roots.length) {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) :
    deriv Θ ((fromData d).liftedPath m t)*deriv ((fromData d).liftedPath m) t=
      CoverAux.eval (canceledCritical d) ((fromData d).path m t)*deriv ((fromData d).path m) t/
        ((fromData d).rawDenominator m t*(fromData d).rawRadical m (rootPower d) t) := by
  let g := fromData d
  have hg := fromData_valid d h
  have hD := compactDen_pos m (Ioo_subset_Icc_self ht) ht.2.ne
  have hDc := Complex.ofReal_ne_zero.mpr (ne_of_gt hD)
  have hδ := (hg.liftedPath_differentiableAt m hm ht).hasDerivAt
  have hup := hg.liftedPath_upper m ⟨ht.1.le,ht.2⟩
  have he := cover_phase_canceled d h hΘ hexp hup
  rw [fromData_denominator d h m (ne_of_gt hD),fromData_radical d h m hm hr ⟨ht.1.le,ht.2⟩,
    fromData_projection d h] at he
  have hc := (hasDerivAt_projection d.ξ d.η hup).scomp t hδ
  have hz : (fun s=>d.z (g.liftedPath m s))=g.path m := funext (fromData_projection d h m)
  change HasDerivAt (fun s=>d.z (g.liftedPath m s)) _ t at hc
  rw [hz] at hc
  have hc' := hc.deriv
  have hden := hg.denominator_ne m hm (Ioo_subset_Icc_self ht)
  have hrad := hg.radical_ne m hm (Ioo_subset_Icc_self ht)
  have ht0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
  have hraw : g.rawDenominator m t*g.rawRadical m (rootPower d) t≠0 :=
    mul_ne_zero (div_ne_zero hden (pow_ne_zero _ hDc))
      (div_ne_zero (mul_ne_zero ht0 hrad) (pow_ne_zero _ hDc))
  apply (eq_div_iff hraw).mpr
  change deriv (g.path m) t=deriv (g.liftedPath m) t*zPrime d.η (g.liftedPath m t) at hc'
  rw [hc']
  simp only [Primitive.projectionDerivative,zPrime] at he ⊢
  linear_combination deriv (g.liftedPath m) t*he

 theorem phasePolynomial_pullback (d : Data) (h : d.Admissible)
    (hN : d.N.natDegree≤d.P.natDegree+1) (hΔ : (d.N^2-d.E).natDegree≤2*d.P.natDegree-2)
    (hr : Even d.roots.length) {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) (m : ℕ) (hm : 0<m)
    {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) :
    (phasePolynomial d m).eval (t : ℂ)/((fromData d).denominator m t*(fromData d).radical m t)=
      deriv Θ ((fromData d).liftedPath m t)*deriv ((fromData d).liftedPath m) t := by
  have hd : numeratorOrder d+3=(fromData d).poles.length+rootPower d := by
    rw [fromData_poles_length]
    unfold numeratorOrder rootPower
    omega
  have hk : ((canceledCritical d).map (algebraMap ℝ ℂ)).natDegree≤numeratorOrder d :=
    Polynomial.natDegree_map_le.trans (canceledCritical_natDegree d h hN hΔ)
  rw [phasePolynomial,phase_kernel (fromData d) (fromData_valid d h) m _ _ hm hd _ hk ht]
  exact (fromData_phase_pullback d h hΘ hexp m hm hr ht).symm

 theorem levelPolynomial_pullback (d : Data) (h : d.Admissible)
    (hN : d.N.natDegree≤d.P.natDegree+1) (hΔ : (d.N^2-d.E).natDegree≤2*d.P.natDegree-2)
    (hr : Even d.roots.length) {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) (m : ℕ) (hm : 0<m)
    {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) :
    (levelPolynomial d m).eval (t : ℂ)/((fromData d).denominator m t*(fromData d).radical m t)=
      (fromData d).path m t*deriv Θ ((fromData d).liftedPath m t)*deriv ((fromData d).liftedPath m) t := by
  have hk : ((canceledCritical d).map (algebraMap ℝ ℂ)).natDegree≤numeratorOrder d :=
    Polynomial.natDegree_map_le.trans (canceledCritical_natDegree d h hN hΔ)
  rw [levelPolynomial,levelNumerator_eq_phase (fromData d) m (numeratorOrder d) hm
    ((canceledCritical d).map (algebraMap ℝ ℂ)) hk
    (ne_of_gt (compactDen_pos m (Ioo_subset_Icc_self ht) ht.2.ne))]
  calc
    _ = (fromData d).path m t*((phasePolynomial d m).eval (t : ℂ)/
        ((fromData d).denominator m t*(fromData d).radical m t)) := by simp only [phasePolynomial]; ring
    _ = _ := by rw [phasePolynomial_pullback d h hN hΔ hr hΘ hexp m hm ht]; ring

#print axioms phasePolynomial_pullback
#print axioms levelPolynomial_pullback
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactors
