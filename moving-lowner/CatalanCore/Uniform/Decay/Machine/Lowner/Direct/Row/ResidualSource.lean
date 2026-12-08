module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Residual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.PackedFactorPoint
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
namespace ResidualKernel
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem payload_value (p : CoefficientData×ℚ) (hv : (packedFactor p).valid=true) (u : ℂ) :
    Packed.polyValue (packedFactor p) u=(factorPayloadBall p).eval u := by
  unfold Packed.polyValue
  rw [←Packed.loadPolynomial_valid (packedFactor p) hv]
  exact KernelPoint.packedFactor_meaning p u

theorem payload_norm {a h : ℚ} (p : CoefficientData×ℚ) (f : ℝ → ℂ)
    (hp : Ball.Encloses a h (factorPayloadBall p) f) (hv : (packedFactor p).valid=true)
    (t : ℝ) (ht : t∈Set.Icc (a:ℝ) ((a+h:ℚ):ℝ)) (u : ℂ) (hu : ‖u‖=1)
    (he : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4) :
    ‖f t-Packed.polyValue (packedFactor p) u‖≤((packedFactor p).radius:ℝ) := by
  have hr : 0≤p.2 := (Packed.polyFacts_of_valid (packedFactor p) hv).radius_nonneg
  have hb := hp t ht u hu he
  rw [payload_value p hv u]
  change ‖f t-(factorPayloadBall p).eval u‖≤(p.2:ℝ)
  change ‖f t-(factorPayloadBall p).eval u‖≤((max p.2 0:ℚ):ℝ) at hb
  simpa only [max_eq_left hr] using hb

theorem payloads_norm {a h : ℚ} (ps : RowFactorList) (fs : List (ℝ → ℂ))
    (hs : List.Forall₂ (Ball.Encloses a h) (ps.map factorPayloadBall) fs)
    (hv : (ps.map packedFactor).all Kernel.Poly.valid=true)
    (t : ℝ) (ht : t∈Set.Icc (a:ℝ) ((a+h:ℚ):ℝ)) (u : ℂ) (hu : ‖u‖=1)
    (he : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4) :
    List.Forall₂ (fun p z => ‖z-Packed.polyValue p u‖≤(p.radius:ℝ))
      (ps.map packedFactor) (fs.map (fun f => f t)) := by
  induction ps generalizing fs with
  | nil => cases hs; exact .nil
  | cons p ps ih =>
    cases hs with
    | cons hp hs =>
      simp only [List.map_cons,List.all_cons,Bool.and_eq_true] at hv
      exact .cons (payload_norm p _ hp hv.1 t ht u hu he) (ih _ hs hv.2)

theorem valid_parts (p : PieceCertificate) (f : RowFactorTriple) (hc : check p f=true) :
    p.v.kernel.valid=true ∧ (f.2.1.map packedFactor).all Kernel.Poly.valid=true ∧
      (f.2.2.map packedFactor).all Kernel.Poly.valid=true ∧
      (f.1.map packedFactor).all Kernel.Poly.valid=true := by
  have h := (check_spec p f hc).2
  simp only [residualFactors,kvFactors,List.all_append,List.all_cons,Bool.and_eq_true] at h
  tauto

theorem check_valid_lists (p : PieceCertificate) (f : RowFactorTriple) (hc : check p f=true) :
    (residualFactors p f).all Kernel.Poly.valid=true ∧ (kvFactors p f).all Kernel.Poly.valid=true := by
  simpa only [List.all_append,Bool.and_eq_true] using (check_spec p f hc).2

theorem coordinate (p : PieceCertificate) (f : RowFactorTriple) (hc : check p f=true)
    (t : ℝ) (ht : t∈Set.Icc (p.a:ℝ) ((p.a+p.h:ℚ):ℝ)) :
    ∃u:ℂ,‖u‖=1 ∧ (t:ℂ)=(p.a:ℂ)+(p.h:ℂ)/2+(p.h:ℂ)*(u+u⁻¹)/4 ∧
      approximation p t=Packed.polyValue p.v.kernel u := by
  have hh : 0<p.h := (check_spec p f hc).1.1
  have ht' : t∈Set.Icc (p.a:ℝ) ((p.a:ℝ)+(p.h:ℝ)) := by simpa only [Rat.cast_add] using ht
  obtain ⟨u,hu,he⟩ := unitCircle_representation (Rat.cast_pos.mpr hh) ht'
  have he' : (t:ℂ)=(p.a:ℂ)+(p.h:ℂ)/2+(p.h:ℂ)*(u+u⁻¹)/4 := by exact_mod_cast he
  exact ⟨u,hu,he',(Packed.kernelFunction_coordinate p.v.kernel (valid_parts p f hc).1
    p.a p.h (ne_of_gt hh) t u hu he').symm⟩

theorem residual_estimate : ResidualEstimate := by
  intro p f hc I hf t ht
  rcases (check_spec p f hc).1 with ⟨hh,hδ0,hδ1,herr,hdeg,hcap,hkvdeg,hkvcap⟩
  obtain ⟨u,hu,he,hV⟩ := coordinate p f hc t ht
  have hv := valid_parts p f hc
  obtain ⟨df,hdf,hdprod⟩ := hf.2.1
  obtain ⟨sf,hsf,hsprod⟩ := hf.2.2
  have hd := payloads_norm f.2.1 df hdf hv.2.1 t ht u hu he
  have hs := payloads_norm f.2.2 sf hsf hv.2.2.1 t ht u hu he
  have hzv : ‖approximation p t-Packed.polyValue p.v.kernel u‖≤(p.v.kernel.radius:ℝ) := by
    rw [hV]
    simp only [sub_self,norm_zero,PackedV.kernel,Rat.cast_zero,le_refl]
  let zs := approximation p t::approximation p t::
    (df.map (fun q => q t))++(df.map (fun q => q t))++sf.map (fun q => q t)
  have hz : List.Forall₂ (fun q z => ‖z-Packed.polyValue q u‖≤(q.radius:ℝ)) (residualFactors p f) zs :=
    .cons hzv (.cons hzv (List.rel_append (List.rel_append hd hd) hs))
  have hb := Packed.residual_actual_bound (residualFactors p f) zs (check_valid_lists p f hc).1
    (metadata p f).residualWidth (metadata p f).residualDepth hdeg hcap u hu hz
  have hprod : zs.prod=(approximation p t)^2*(I.denominator t)^2*I.radicand t := by
    simp only [zs,List.prod_cons,List.prod_append,hdprod t,(hsprod t).1]
    ring
  rw [hprod] at hb
  simpa only [residualError,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using hb

theorem kv_estimate : KvEstimate := by
  intro p f hc I hf t ht
  rcases (check_spec p f hc).1 with ⟨hh,hδ0,hδ1,herr,hdeg,hcap,hkvdeg,hkvcap⟩
  obtain ⟨u,hu,he,hV⟩ := coordinate p f hc t ht
  have hv := valid_parts p f hc
  obtain ⟨kf,hkf,hkprod⟩ := hf.1
  have hk := payloads_norm f.1 kf hkf hv.2.2.2 t ht u hu he
  have hzv : ‖approximation p t-Packed.polyValue p.v.kernel u‖≤(p.v.kernel.radius:ℝ) := by
    rw [hV]
    simp only [sub_self,norm_zero,PackedV.kernel,Rat.cast_zero,le_refl]
  let zs := approximation p t::kf.map (fun q => q t)
  have hz : List.Forall₂ (fun q z => ‖z-Packed.polyValue q u‖≤(q.radius:ℝ)) (kvFactors p f) zs := .cons hzv hk
  have hb := Packed.kv_actual_bound (kvFactors p f) zs (check_valid_lists p f hc).2
    (metadata p f).integralWidth (metadata p f).integralDepth hkvdeg hkvcap u hu hz
  have hprod : zs.prod=I.numerator t*approximation p t := by
    simp only [zs,List.prod_cons,hkprod t]
    ring
  rw [hprod] at hb
  simpa only [kvBound,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using hb

/-- The residual implementation is CLOSED: no numerical or analytic premise. -/
noncomputable def packedResidualKernel : PackedResidualKernel := ofEstimates residual_estimate kv_estimate

#print axioms payload_value
#print axioms payloads_norm
#print axioms residual_estimate
#print axioms kv_estimate
#print axioms packedResidualKernel
end ResidualKernel
end CatalanCore.Uniform.Decay.Machine.Direct
