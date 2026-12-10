module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.JetExact
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.CheckedBounds
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarShift
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Continuation
open scoped BigOperators

theorem jetCheck_remainder_zero {bases : Powers} {width : ℕ} {p : Jet} {bs : List (ℕ×ℕ)}
    (hc : Arithmetic.jetCheck bases width p bs=true) : p.bounds.remainder=0 := by
  have hparts : decide ((p.centre::p.first).length=bs.length ∧ p.bounds.remainder=0)=true ∧
      ((p.centre::p.first).zip bs).all (fun (q,b) => q.boundCheck bases width q.readDepth b.1 b.2)=true := by
    simpa only [Arithmetic.jetCheck,Bool.and_eq_true] using hc
  exact (of_decide_eq_true hparts.1).2

theorem jetCheck_tail_sound {bases : Powers} {width scale : ℕ} {p : Jet}
    {f : (Fin 4 → ℝ) → ℂ → ℂ} (hp : p.Realizes 4 bases width scale f)
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d)
    {bs : List (ℕ×ℕ)} (hcheck : Arithmetic.jetCheck bases width p bs=true)
    (η : Fin 4 → ℝ) (hη : ∀ i, |η i|≤1) (z : ℂ) (hz : ‖z‖=1) :
    ‖f η z-f (fun _ => 0) z-(η 0:ℂ)*(f (Pi.single 0 1) z-f (fun _ => 0) z)‖≤
      thresholdSum (bs.drop 2) := by
  have hf : Fin.succ (2:Fin 3)=(3:Fin 4) := by decide
  have hfirst : p.first=[hp.firstPoly 0,hp.firstPoly 1,hp.firstPoly 2,hp.firstPoly 3] := by
    rw [hp.first_eq]
    simp only [List.ofFn_succ,List.ofFn_zero,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,hf]
  have hparts : decide ((p.centre::p.first).length=bs.length ∧ p.bounds.remainder=0)=true ∧
      ((p.centre::p.first).zip bs).all (fun (q,b) => q.boundCheck bases width q.readDepth b.1 b.2)=true := by
    simpa only [Arithmetic.jetCheck,Bool.and_eq_true] using hcheck
  have hprop : (p.centre::p.first).length=bs.length ∧ p.bounds.remainder=0 := of_decide_eq_true hparts.1
  have hlen : bs.length=5 := by rw [hfirst] at hprop; simpa using hprop.1.symm
  obtain ⟨b0,b1,b2,b3,b4,hbs⟩ := list_of_length_five bs hlen
  have hchecks := hparts.2
  rw [hfirst,hbs] at hchecks
  simp only [List.zip_cons_cons,List.zip_nil_left,List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at hchecks
  have htail := checked_list_norm_sum
    (List.Forall₂.cons (hp.first_enc 1) (List.Forall₂.cons (hp.first_enc 2)
      (List.Forall₂.cons (hp.first_enc 3) List.Forall₂.nil)))
    (fun q _ => Powers.value_pos bases _ ha hb hc hd) [b2,b3,b4] rfl
    (by simpa only [List.zip_cons_cons,List.zip_nil_left,List.all_cons,List.all_nil,Bool.and_eq_true,and_true] using hchecks.2.2) z hz
  have hrep := zero_remainder_affine hp hprop.2 η hη z hz
  have hzero := zero_remainder_centre hp hprop.2 z hz
  have hone := zero_remainder_first hp hprop.2 0 z hz
  have heq : f η z-f (fun _ => 0) z-(η 0:ℂ)*(f (Pi.single 0 1) z-f (fun _ => 0) z)=
      affineLinear (fun j : Fin 3 => hp.firstFunction j.succ z) (fun j => η j.succ) := by
    rw [hone,hrep,hzero]
    simp only [affineLinear,Fin.sum_univ_succ,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,hf]
    ring
  rw [heq]
  calc
    _≤∑ j : Fin 3, ‖hp.firstFunction j.succ z‖ := norm_affineLinear_le _ _ (fun j => hη j.succ)
    _≤thresholdSum (bs.drop 2) := by
      simpa [hbs,Fin.sum_univ_succ,hf,add_assoc] using htail

#print axioms jetCheck_tail_sound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
