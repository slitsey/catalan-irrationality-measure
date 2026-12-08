module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Runtime
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Product
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open Lowner.Integrals Lowner.Numbers.Enclosures.Sheet Set
open Fast.Packing
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem mul_error_gap (a a0 b b0 : ℂ) (ma mb ra rb : ℝ)
    (ha0 : ‖a0‖≤ma) (hb0 : ‖b0‖≤mb) (ha : ‖a-a0‖≤ra) (hb : ‖b-b0‖≤rb) :
    ‖a*b-a0*b0‖≤(ma+ra)*(mb+rb)-ma*mb := by
  have hbn : ‖b‖≤mb+rb := by
    have he : b=(b-b0)+b0 := by ring
    rw [he]
    exact (norm_add_le _ _).trans (by linarith)
  have he : a*b-a0*b0=(a-a0)*b+a0*(b-b0) := by ring
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add (norm_mul_le_of_le ha hbn)
    (norm_mul_le_of_le ha0 hb))).trans (by ring_nf; exact le_rfl)

theorem pow_norm_error (z z0 : ℂ) (m r : ℝ) (hm : ‖z0‖≤m) (hr : ‖z-z0‖≤r) (n : ℕ) :
    ‖z0^n‖≤m^n ∧ ‖z^n-z0^n‖≤(m+r)^n-m^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · simpa only [pow_succ] using norm_mul_le_of_le ih.1 hm
    · have he := mul_error_gap (z^n) (z0^n) z z0 (m^n) m ((m+r)^n-m^n) r ih.1 hm ih.2 hr
      simpa only [add_sub_cancel,pow_succ] using he

theorem monomial_error (c c0 z z0 d d0 : ℂ) (m mz md rc rz rd : ℝ) (j k : ℕ)
    (hc0 : ‖c0‖≤m) (hz0 : ‖z0‖≤mz) (hd0 : ‖d0‖≤md)
    (hc : ‖c-c0‖≤rc) (hz : ‖z-z0‖≤rz) (hd : ‖d-d0‖≤rd) :
    ‖c*z^j*d^k-c0*z0^j*d0^k‖≤
      (m+rc)*(mz+rz)^j*(md+rd)^k-m*mz^j*md^k := by
  have hZ := pow_norm_error z z0 mz rz hz0 hz j
  have hD := pow_norm_error d d0 md rd hd0 hd k
  have hC0 := norm_mul_le_of_le hc0 hZ.1
  have hCZ := mul_error_gap c c0 (z^j) (z0^j) m (mz^j) rc ((mz+rz)^j-mz^j) hc0 hZ.1 hc hZ.2
  have hCZ' : ‖c*z^j-c0*z0^j‖≤(m+rc)*(mz+rz)^j-m*mz^j := by
    simpa only [add_sub_cancel] using hCZ
  have he := mul_error_gap (c*z^j) (c0*z0^j) (d^k) (d0^k) (m*mz^j) (md^k)
    ((m+rc)*(mz+rz)^j-m*mz^j) ((md+rd)^k-md^k) hC0 hD.1 hCZ' hD.2
  simpa only [add_sub_cancel] using he

noncomputable def coefficientValue (bits : ℕ) (c : (ℤ×ℤ)×ℚ) : ℂ :=
  Coefficients.normalizer (coefficientDisk bits c).centre

theorem coefficientValue_eq (bits : ℕ) (c : (ℤ×ℤ)×ℚ) :
    coefficientValue bits c=GaussianInt.toComplex (⟨c.1.1,c.1.2⟩:GaussianInt)/(2^bits:ℂ) := by
  simp only [coefficientValue,coefficientDisk,Coefficients.normalizer,GaussianInt.toComplex_def',
    Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_intCast]
  ring

theorem coefficientValue_bound (bits : ℕ) (c : (ℤ×ℤ)×ℚ) :
    ‖coefficientValue bits c‖≤(centreMass c.1:ℝ)/(2^bits:ℝ) := by
  rw [coefficientValue_eq,norm_div]
  simpa [centreMass,gaussianMass] using div_le_div_of_nonneg_right
    (gaussian_norm_mass (⟨c.1.1,c.1.2⟩:GaussianInt)) (by positivity : (0:ℝ)≤2^bits)

noncomputable def homogeneousValue (cs : List ℂ) (z d : ℂ) : ℂ :=
  ((cs.zipIdx).map (fun (c,j) => c*z^j*d^(cs.length-1-j))).sum

noncomputable def centreCoefficients (p : KernelCache) : List ℂ :=
  p.coefficients.map (coefficientValue p.bits)

theorem coefficient_sum_error (bits degree index : ℕ) (cs : List ((ℤ×ℤ)×ℚ)) (values : List ℂ)
    (z z0 d d0 : ℂ) (mz md rz rd : ℝ)
    (hz0 : ‖z0‖≤mz) (hd0 : ‖d0‖≤md) (hz : ‖z-z0‖≤rz) (hd : ‖d-d0‖≤rd)
    (hc : List.Forall₂ (fun c v => (coefficientDisk bits c).Contains v) cs values) :
    ‖((values.zipIdx index).map (fun (v,j) => v*z^j*d^(degree-j))).sum -
      ((cs.zipIdx index).map (fun (c,j) => coefficientValue bits c*z0^j*d0^(degree-j))).sum‖ ≤
    ((cs.zipIdx index).map (fun (c,j) =>
      ((centreMass c.1:ℝ)/(2^bits:ℝ)+(c.2:ℝ))*(mz+rz)^j*(md+rd)^(degree-j)-
        (centreMass c.1:ℝ)/(2^bits:ℝ)*mz^j*md^(degree-j))).sum := by
  induction hc generalizing index with
  | nil => simp
  | @cons c v cs vs hcv hcs ih =>
    have hhead := monomial_error v (coefficientValue bits c) z z0 d d0
      ((centreMass c.1:ℝ)/(2^bits:ℝ)) mz md (c.2:ℝ) rz rd index (degree-index)
      (coefficientValue_bound bits c) hz0 hd0 hcv hz hd
    have htail := ih (index+1)
    simp only [List.zipIdx_cons,List.map_cons,List.sum_cons]
    rw [show v*z^index*d^(degree-index)+
        ((vs.zipIdx (index+1)).map (fun (v,j) => v*z^j*d^(degree-j))).sum -
        (coefficientValue bits c*z0^index*d0^(degree-index)+
        ((cs.zipIdx (index+1)).map (fun (c,j) => coefficientValue bits c*z0^j*d0^(degree-j))).sum) =
      (v*z^index*d^(degree-index)-coefficientValue bits c*z0^index*d0^(degree-index))+
        (((vs.zipIdx (index+1)).map (fun (v,j) => v*z^j*d^(degree-j))).sum -
        ((cs.zipIdx (index+1)).map (fun (c,j) => coefficientValue bits c*z0^j*d0^(degree-j))).sum) by ring]
    exact (norm_add_le _ _).trans (add_le_add hhead htail)

theorem radius_cast (p : KernelCache) (z d : Kernel.Poly) :
    (p.radius z d:ℝ)=((p.coefficients.zipIdx).map (fun (c,j) =>
      ((centreMass c.1:ℝ)/(2^p.bits:ℝ)+(c.2:ℝ))*((z.mass:ℝ)+(z.radius:ℝ))^j*
        ((d.mass:ℝ)+(d.radius:ℝ))^(p.coefficients.length-1-j)-
        (centreMass c.1:ℝ)/(2^p.bits:ℝ)*(z.mass:ℝ)^j*(d.mass:ℝ)^(p.coefficients.length-1-j))).sum := by
  have hcast (xs : List ℚ) : (xs.sum:ℝ)=(xs.map (fun q : ℚ => (q:ℝ))).sum := by
    induction xs with
    | nil => simp
    | cons q qs ih => simp only [List.sum_cons,List.map_cons,Rat.cast_add,ih]
  unfold radius
  rw [hcast,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨c,j⟩ _
  simp only [Function.comp_def,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_div,
    Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat]

theorem radius_pointwise (p : KernelCache) (cs : List ℂ) (z d : Kernel.Poly)
    (hzv : z.valid=true) (hdv : d.valid=true)
    (hc : List.Forall₂ Disk.Contains p.disks cs) (u Z D : ℂ) (hu : ‖u‖=1)
    (hz : ‖Z-Packed.polyValue z u‖≤(z.radius:ℝ))
    (hd : ‖D-Packed.polyValue d u‖≤(d.radius:ℝ)) :
    ‖homogeneousValue cs Z D-homogeneousValue p.centreCoefficients (Packed.polyValue z u) (Packed.polyValue d u)‖ ≤
      (p.radius z d:ℝ) := by
  have hcoeff : List.Forall₂ (fun c v => (coefficientDisk p.bits c).Contains v) p.coefficients cs := by
    simpa only [disks,List.forall₂_map_left_iff] using hc
  have hlen := hcoeff.length_eq
  have he := coefficient_sum_error p.bits (p.coefficients.length-1) 0 p.coefficients cs
    Z (Packed.polyValue z u) D (Packed.polyValue d u) (z.mass:ℝ) (d.mass:ℝ) (z.radius:ℝ) (d.radius:ℝ)
    (Packed.polyValue_bound z hzv u hu) (Packed.polyValue_bound d hdv u hu) hz hd hcoeff
  rw [radius_cast]
  simpa only [homogeneousValue,centreCoefficients,List.length_map,List.zipIdx_map,List.map_map,
    Function.comp_def,Prod.map,id_eq,←hlen] using he

#print axioms radius_pointwise
#print axioms monomial_error
#print axioms coefficientValue_bound
#print axioms coefficient_sum_error
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
