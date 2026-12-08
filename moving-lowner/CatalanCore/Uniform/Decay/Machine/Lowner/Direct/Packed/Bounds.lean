module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Residual
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Fast.Packing Polynomial Complex
 theorem normalized_polynomial_bound (P : Polynomial GaussianInt) (N bits pole : ℕ) (hd : P.natDegree<N)
    (u : ℂ) (hu : ‖u‖=1) :
    ‖P.eval₂ GaussianInt.toComplex u/(2^bits:ℂ)/u^pole‖≤(polynomialMass P:ℝ)/(2^bits:ℝ) := by
  have he := gaussian_eval_mass_range P N hd u hu.le
  rw [←polynomialMass_range P N hd] at he
  have hh := div_le_div_of_nonneg_right he (by positivity : (0:ℝ)≤2^bits)
  simpa [norm_div,norm_pow,hu] using hh
 theorem residual_centre_bound (ps : List Kernel.Poly) (hv : ps.all Kernel.Poly.valid=true) (w d : ℕ)
    (hd : (ps.map (fun p=>p.count-1)).sum<2^d)
    (hcap : Kernel.productNat (ps.map Kernel.Poly.integerMass)+2^((ps.map Kernel.Poly.bits).sum)<2^(w-2))
    (u : ℂ) (hu : ‖u‖=1) :
    ‖1-kernelListValue ps u‖≤(Kernel.signedMass w d (packedResidual ps w):ℝ)/(2^((ps.map Kernel.Poly.bits).sum):ℝ) := by
  have hu0 : u≠0 := by intro hz; simpa [hz] using hu
  let P := kernelListPolynomial ps
  let k := (ps.map Kernel.Poly.pole).sum
  let bits := (ps.map Kernel.Poly.bits).sum
  have hdeg : (residualPolynomial P k bits).natDegree<2^d :=
    (residual_degree_le P k bits).trans_lt
      (max_lt_iff.mpr ⟨(kernelList_degree ps hv).trans_lt hd,(kernelPole_le_degree ps hv).trans_lt hd⟩)
  have hb := normalized_polynomial_bound (residualPolynomial P k bits) (2^d) bits k hdeg u hu
  have hpoly : (residualPolynomial P k bits).eval₂ GaussianInt.toComplex u=P.eval₂ GaussianInt.toComplex u-(2^bits:ℂ)*u^k := by
    simp [residualPolynomial,eval₂_sub,eval₂_monomial,map_ofNat]
  have hid : 1-kernelListValue ps u= -((residualPolynomial P k bits).eval₂ GaussianInt.toComplex u/(2^bits:ℂ)/u^k) := by
    rw [←kernelList_value ps u hu0,hpoly]
    change 1-P.eval₂ GaussianInt.toComplex u/(2^bits:ℂ)/u^k= -((P.eval₂ GaussianInt.toComplex u-(2^bits:ℂ)*u^k)/(2^bits:ℂ)/u^k)
    field_simp [hu0]
    <;> ring
  rw [hid,norm_neg,packedResidual_exact ps hv w d hd hcap]
  exact hb
 theorem kv_centre_bound (ps : List Kernel.Poly) (hv : ps.all Kernel.Poly.valid=true) (w d : ℕ)
    (hd : (ps.map (fun p=>p.count-1)).sum<2^d)
    (hcap : Kernel.productNat (ps.map Kernel.Poly.integerMass)<2^(w-2)) (u : ℂ) (hu : ‖u‖=1) :
    ‖kernelListValue ps u‖≤(Kernel.signedMass w d (Kernel.cprod (ps.map (fun p=>p.load w))):ℝ)/(2^((ps.map Kernel.Poly.bits).sum):ℝ) := by
  have hu0 : u≠0 := by intro hz; simpa [hz] using hu
  have hdeg := (kernelList_degree ps hv).trans_lt hd
  have hb := normalized_polynomial_bound (kernelListPolynomial ps) (2^d) ((ps.map Kernel.Poly.bits).sum) ((ps.map Kernel.Poly.pole).sum) hdeg u hu
  rw [kernelList_value ps u hu0] at hb
  by_cases hw : w=0
  · have hcap0 : Kernel.productNat (ps.map Kernel.Poly.integerMass)=0 := by simpa only [hw,Nat.zero_sub,pow_zero,Nat.lt_one_iff] using hcap
    have hm : polynomialMass (kernelListPolynomial ps)=0 := Nat.eq_zero_of_le_zero (by simpa only [hcap0] using kernelList_mass ps hv)
    rw [hm,Nat.cast_zero,zero_div] at hb
    exact hb.trans (by positivity)
  · have hw' : 0<w := Nat.pos_of_ne_zero hw
    have hc : polynomialMass (kernelListPolynomial ps)<2^(w-1) :=
      (kernelList_mass ps hv).trans_lt (hcap.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [kernelList_encode ps hv w hw',kernel_mass_polynomial w d hw' _ hdeg hc]
    exact hb
 theorem residual_actual_bound (ps : List Kernel.Poly) (zs : List ℂ) (hv : ps.all Kernel.Poly.valid=true)
    (w d : ℕ) (hd : (ps.map (fun p=>p.count-1)).sum<2^d)
    (hcap : Kernel.productNat (ps.map Kernel.Poly.integerMass)+2^((ps.map Kernel.Poly.bits).sum)<2^(w-2))
    (u : ℂ) (hu : ‖u‖=1)
    (hz : List.Forall₂ (fun p z=>‖z-polyValue p u‖≤(p.radius:ℝ)) ps zs) :
    ‖1-zs.prod‖≤(Kernel.signedMass w d (packedResidual ps w):ℝ)/(2^((ps.map Kernel.Poly.bits).sum):ℝ)+(Kernel.radiusProduct ps:ℝ) := by
  have hc := residual_centre_bound ps hv w d hd hcap u hu
  have he := product_error ps zs u hu hv hz
  have hid : 1-zs.prod=(1-kernelListValue ps u)+(kernelListValue ps u-zs.prod) := by ring
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add hc (by simpa only [kernelListValue,norm_sub_rev] using he))
 theorem kv_actual_bound (ps : List Kernel.Poly) (zs : List ℂ) (hv : ps.all Kernel.Poly.valid=true)
    (w d : ℕ) (hd : (ps.map (fun p=>p.count-1)).sum<2^d)
    (hcap : Kernel.productNat (ps.map Kernel.Poly.integerMass)<2^(w-2)) (u : ℂ) (hu : ‖u‖=1)
    (hz : List.Forall₂ (fun p z=>‖z-polyValue p u‖≤(p.radius:ℝ)) ps zs) :
    ‖zs.prod‖≤(Kernel.signedMass w d (Kernel.cprod (ps.map (fun p=>p.load w))):ℝ)/(2^((ps.map Kernel.Poly.bits).sum):ℝ)+(Kernel.radiusProduct ps:ℝ) := by
  have hc := kv_centre_bound ps hv w d hd hcap u hu
  have he := product_error ps zs u hu hv hz
  have hid : zs.prod=kernelListValue ps u+(zs.prod-kernelListValue ps u) := by ring
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add hc he)
#print axioms residual_centre_bound
#print axioms kv_centre_bound
#print axioms residual_actual_bound
#print axioms kv_actual_bound
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
