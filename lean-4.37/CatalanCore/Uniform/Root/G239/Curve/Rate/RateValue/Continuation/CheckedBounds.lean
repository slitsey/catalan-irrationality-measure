module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.UnitArithmetic
public import CatalanCore.Uniform.Root.G239.Curve.Loop.JetRepresentation
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open scoped BigOperators

noncomputable def thresholdSum (bs : List (ℕ×ℕ)) : ℝ :=
  (bs.map (fun b => (b.1:ℝ)/(b.2:ℝ))).sum

theorem represented_bound_check {bases : Powers} {width : ℕ} {p : Poly} {f : ℂ → ℂ}
    (hp : Realizes bases width p f) (hd : 0<p.denominator.value bases)
    {b : ℕ×ℕ} (hc : p.boundCheck bases width p.readDepth b.1 b.2=true)
    (z : ℂ) (hz : ‖z‖=1) : ‖f z‖≤(b.1:ℝ)/(b.2:ℝ) := by
  obtain ⟨P,hP,hf⟩ := hp
  rw [hf z hz]
  exact Poly.boundCheck_sound bases width p.readDepth p b.1 b.2 P hP hd hc z hz

theorem checked_list_norm_sum {bases : Powers} {width : ℕ}
    {ps : List Poly} {fs : List (ℂ → ℂ)}
    (hm : List.Forall₂ (Realizes bases width) ps fs)
    (hd : ∀ p∈ps, 0<p.denominator.value bases) (bs : List (ℕ×ℕ))
    (hl : ps.length=bs.length)
    (hc : (ps.zip bs).all (fun (p,b) => p.boundCheck bases width p.readDepth b.1 b.2)=true)
    (z : ℂ) (hz : ‖z‖=1) : (fs.map (fun f => ‖f z‖)).sum≤thresholdSum bs := by
  induction hm generalizing bs with
  | nil => cases bs <;> simp_all [thresholdSum]
  | @cons p f ps fs hp hm ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have hc' : p.boundCheck bases width p.readDepth b.1 b.2=true ∧
          (ps.zip bs).all (fun (p,b) => p.boundCheck bases width p.readDepth b.1 b.2)=true := by
        simpa only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] using hc
      have h0 := represented_bound_check hp (hd p (by simp)) hc'.1 z hz
      have h1 := ih (fun q hq => hd q (by simp [hq])) bs (by simpa using hl) hc'.2
      simpa [thresholdSum] using add_le_add h0 h1

theorem jetCheck_sound {n : ℕ} {bases : Powers} {width scale : ℕ} {p : Jet}
    {f : (Fin n → ℝ) → ℂ → ℂ} (hp : p.Realizes n bases width scale f)
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d)
    {bs : List (ℕ×ℕ)} (hcheck : Arithmetic.jetCheck bases width p bs=true)
    (η : Fin n → ℝ) (hη : ∀ i, |η i|≤1) (z : ℂ) (hz : ‖z‖=1) :
    ‖f η z‖≤thresholdSum bs := by
  have hparts : decide ((p.centre::p.first).length=bs.length ∧ p.bounds.remainder=0)=true ∧
      ((p.centre::p.first).zip bs).all (fun (q,b) => q.boundCheck bases width q.readDepth b.1 b.2)=true := by
    simpa only [Arithmetic.jetCheck,Bool.and_eq_true] using hcheck
  have hh : (p.centre::p.first).length=bs.length ∧ p.bounds.remainder=0 :=
    of_decide_eq_true hparts.1
  have hchecks := hparts.2
  have hm : List.Forall₂ (Realizes bases width)
      (p.centre::p.first) (hp.centreFunction::List.ofFn hp.firstFunction) := by
    rw [hp.first_eq]
    apply List.Forall₂.cons hp.centre_enc
    apply List.forall₂_of_length_eq_of_get (by simp)
    intro i hi hj
    simpa using hp.first_enc ⟨i,by simpa using hi⟩
  have hsum := checked_list_norm_sum hm
    (fun q _ => Powers.value_pos bases _ ha hb hc hd) bs hh.1 hchecks z hz
  have hr := hp.remainder_bound η hη z hz
  rw [hh.2,Nat.cast_zero,zero_div] at hr
  have he : f η z=hp.centreFunction z+affineLinear (fun i => hp.firstFunction i z) η := by
    have he := norm_eq_zero.mp (le_antisymm hr (norm_nonneg _))
    linear_combination he
  rw [he]
  calc
    _≤‖hp.centreFunction z‖+‖affineLinear (fun i => hp.firstFunction i z) η‖ := norm_add_le _ _
    _≤‖hp.centreFunction z‖+∑ i, ‖hp.firstFunction i z‖ :=
      add_le_add le_rfl (norm_affineLinear_le _ η hη)
    _≤thresholdSum bs := by simpa [List.map_ofFn,List.sum_ofFn,Function.comp_def] using hsum

#print axioms jetCheck_sound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
