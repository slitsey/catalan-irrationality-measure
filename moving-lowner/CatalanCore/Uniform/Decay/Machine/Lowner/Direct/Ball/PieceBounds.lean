module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.PieceSemantics
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralCoordinates
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PieceProof
open Set

private theorem append_values {α β : Type*} {r : α→β→Prop} {xs ys : List α} {as bs : List β}
    (hx : List.Forall₂ r xs as) (hy : List.Forall₂ r ys bs) : List.Forall₂ r (xs++ys) (as++bs) := by
  induction hx with
  | nil => exact hy
  | cons hh ht ih => exact .cons hh ih

theorem actual_estimates (pc : PieceCertificate) (factors : RowFactorTriple) (I : IntegralData)
    (imaginary negate : Bool) (hf : FactorsEnclose pc.a pc.h factors I)
    (hc : (kernelPiece pc factors imaginary negate).check=true) :
    let p := kernelPiece pc factors imaginary negate
    ∀t∈Icc (pc.a:ℝ) ((pc.a+pc.h:ℚ):ℝ),
      ‖1-(vFunction p t)^2*(I.denominator t)^2*I.radicand t‖≤(pc.delta:ℝ) ∧
      ‖signedNumerator I negate t*vFunction p t‖≤((kvMass p+kvRadius p:ℚ):ℝ) ∧
      ‖signedNumerator I negate t*vFunction p t-gFunction p t‖≤(kvRadius p:ℝ) := by
  let p := kernelPiece pc factors imaginary negate
  have hp := checked p hc
  have hv : p.v.valid=true ∧ p.D.all Kernel.Poly.valid=true ∧ p.S.all Kernel.Poly.valid=true ∧ p.K.all Kernel.Poly.valid=true := by
    simpa only [List.all_cons,List.all_append,Bool.and_eq_true,and_assoc] using hp.valid
  obtain ⟨df,hdf,hdprod⟩ := hf.2.1
  obtain ⟨sf,hsf,hsprod⟩ := hf.2.2
  obtain ⟨kf,hkf,hkprod⟩ := signedPayloads_enclose I factors.1 hf.1 negate
  have hK : p.K=(signedPayloads factors.1 negate).map packedFactor := by
    cases negate <;> rfl
  dsimp only
  intro t ht
  obtain ⟨u,hu,he⟩ := unitCircle_representation (a:=(pc.a:ℝ)) (h:=(pc.h:ℝ))
    (Rat.cast_pos.mpr hp.positive_h) (by simpa only [Rat.cast_add] using ht)
  have he' : (t:ℂ)=(pc.a:ℂ)+(pc.h:ℂ)/2+(pc.h:ℂ)*(u+u⁻¹)/4 := by
    simpa only [Complex.ofReal_ratCast] using he
  have hd := payload_values factors.2.1 df hdf hv.2.1 t ht u hu he'
  have hs := payload_values factors.2.2 sf hsf hv.2.2.1 t ht u hu he'
  have hk := payload_values (signedPayloads factors.1 negate) kf hkf (by rw [←hK]; exact hv.2.2.2) t ht u hu he'
  have hvu : vFunction p t=Packed.polyValue p.v u :=
    (Packed.kernelFunction_coordinate p.v hv.1 p.a p.h hp.positive_h.ne' t u hu he').symm
  have hzv : ‖vFunction p t-Packed.polyValue p.v u‖≤(p.v.radius:ℝ) := by
    rw [hvu,sub_self,norm_zero]
    exact Rat.cast_nonneg.mpr (Packed.polyFacts_of_valid p.v hv.1).radius_nonneg
  let zs := vFunction p t::vFunction p t::(df.map (fun f=>f t))++(df.map (fun f=>f t))++(sf.map (fun f=>f t))
  have hz : List.Forall₂ (fun q z=>‖z-Packed.polyValue q u‖≤(q.radius:ℝ)) (residualFactors p) zs :=
    .cons hzv (.cons hzv (append_values (append_values hd hd) hs))
  have hr := Packed.residual_actual_bound (residualFactors p) zs hp.residual_valid p.residualWidth p.residualDepth
    hp.residual_degree hp.residual_cap u hu hz
  have hzs : zs.prod=(vFunction p t)^2*(I.denominator t)^2*I.radicand t := by
    simp only [zs,List.prod_cons,List.prod_append,hdprod,(hsprod t).1]
    ring
  rw [hzs] at hr
  have hk' : List.Forall₂ (fun q z=>‖z-Packed.polyValue q u‖≤(q.radius:ℝ)) p.K (kf.map (fun f=>f t)) := by
    rw [hK]; exact hk
  let ks := vFunction p t::kf.map (fun f=>f t)
  have hzk : List.Forall₂ (fun q z=>‖z-Packed.polyValue q u‖≤(q.radius:ℝ)) (kvFactors p) ks := .cons hzv hk'
  have hb := Packed.kv_actual_bound (kvFactors p) ks hp.kv_valid p.integralWidth p.integralDepth
    hp.kv_degree hp.kv_cap u hu hzk
  have hks : ks.prod=signedNumerator I negate t*vFunction p t := by
    simp only [ks,List.prod_cons,hkprod,mul_comm]
  rw [hks] at hb
  have ha := Packed.product_error (kvFactors p) ks u hu hp.kv_valid hzk
  change ‖ks.prod-Packed.kernelListValue (kvFactors p) u‖≤_ at ha
  rw [hks,list_coordinate _ hp.kv_valid p.a p.h hp.positive_h.ne' t u hu he'] at ha
  have hdelta := (Rat.cast_le (K:=ℝ)).mpr hp.residual
  simp only [Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] at hdelta
  refine ⟨hr.trans hdelta,?_,ha⟩
  simpa only [kvMass,kvRadius,kvPacked,kvTotal,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using hb

#print axioms actual_estimates
end CatalanCore.Uniform.Decay.Machine.Direct.PieceProof
