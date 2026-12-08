module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Expressions
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.BoundaryCoordinates
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.TraceSignsAlgebra
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.PhaseChainCertificate
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs
open Set Filter Topology Complex Polynomial CoverAux Band SolveAux

/-- Exact Gaussian rational orientation; magnitudes never enter a sign check. -/
def rootUnit : List Bool → ℚ×ℚ
  | [] => (1,0)
  | b::bs => if b then (-(rootUnit bs).2,(rootUnit bs).1) else rootUnit bs
noncomputable def unitValue (u : ℚ×ℚ) : ℂ := (u.1 : ℂ)+(u.2 : ℂ)*I
 theorem unitValue_nil : unitValue (rootUnit [])=1 := by simp [unitValue,rootUnit]
 theorem unitValue_cons (b : Bool) (bs : List Bool) :
    unitValue (rootUnit (b::bs))=(if b then I else 1)*unitValue (rootUnit bs) := by
  cases b <;> apply Complex.ext <;> simp [rootUnit,unitValue,Complex.mul_re,Complex.mul_im]

def RootOrder (x : ℝ) (rs : List ℝ) (bs : List Bool) : Prop :=
  List.Forall₂ (fun r b => if b then x<r else r<x) rs bs

private theorem sqrt_real_nonneg {a : ℝ} (ha : 0≤a) :
    Complex.sqrt (a : ℂ)=(Real.sqrt a : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,show (a+a)/2=a by ring]

 theorem radical_positive_unit {r x : ℝ} {b : Bool}
    (h : if b then x<r else r<x) :
    ∃ m : ℝ,0<m ∧ realRadicalExtension r x (x : ℂ)=(m : ℂ)*(if b then I else 1) := by
  cases b with
  | false =>
    have hr : r<x := h
    refine ⟨Real.sqrt (x-r),Real.sqrt_pos.mpr (sub_pos.mpr hr),?_⟩
    rw [realRadicalExtension,if_neg (not_lt.mpr hr.le)]
    rw [←ofReal_sub,sqrt_real_nonneg (sub_nonneg.mpr hr.le)]
    simp
  | true =>
    have hr : x<r := h
    refine ⟨Real.sqrt (r-x),Real.sqrt_pos.mpr (sub_pos.mpr hr),?_⟩
    rw [realRadicalExtension,if_pos hr]
    rw [←ofReal_sub,sqrt_real_nonneg (sub_nonneg.mpr hr.le)]
    simp only [ite_true]
    ring

 theorem roots_positive_unit {x : ℝ} {rs : List ℝ} {bs : List Bool} (h : RootOrder x rs bs) :
    ∃ m : ℝ,0<m ∧ (rs.map (fun r => realRadicalExtension r x (x : ℂ))).prod=
      (m : ℂ)*unitValue (rootUnit bs) := by
  induction h with
  | nil => exact ⟨1,by norm_num,by simp [unitValue,rootUnit]⟩
  | @cons r b rs bs hr htail ih =>
    obtain ⟨m,hm,he⟩ := radical_positive_unit hr
    obtain ⟨v,hv,hvE⟩ := ih
    refine ⟨m*v,mul_pos hm hv,?_⟩
    simp only [List.map_cons,List.prod_cons,he,hvE,ofReal_mul,unitValue_cons]
    ring

 theorem y_positive_unit (d : Data) (hA : 0<d.A) (heta : 0<d.η)
    {x : ℝ} {bs : List Bool} (hr : RootOrder x d.roots bs) :
    ∃ m : ℝ,0<m ∧ d.yExtension x (rawLift d x : ℂ)=
      (m : ℂ)*((d.H.eval x : ℝ) : ℂ)*unitValue (rootUnit bs) := by
  obtain ⟨v,hv,he⟩ := roots_positive_unit hr
  refine ⟨Real.sqrt d.A*Primitive.R d.ξ d.η x*v,
    mul_pos (mul_pos (Real.sqrt_pos.mpr hA) (Primitive.R_positive d.ξ d.η x heta)) hv,?_⟩
  have htip : tipRoot d.η (rawLift d x : ℂ)=(Primitive.R d.ξ d.η x : ℂ) :=
    Trace.tipRoot_coordinate d.ξ d.η x heta
  rw [Data.yExtension,Data.z_ofReal,rawLift_projection d heta x,eval_real,
    htip]
  change (Real.sqrt d.A : ℂ)*((d.H.eval x : ℝ) : ℂ)*(Primitive.R d.ξ d.η x : ℂ)*
    (d.roots.map (fun r => realRadicalExtension r x (x : ℂ))).prod=_
  rw [he]
  push_cast
  ring

 theorem pi_positive_unit (d : Data) {x : ℝ} {bs : List Bool}
    (hr : RootOrder x [1,d.e] bs) :
    ∃ m : ℝ,0<m ∧ d.piExtension x (x : ℂ)=
      (m : ℂ)*((d.P.eval x : ℝ) : ℂ)*unitValue (rootUnit bs) := by
  obtain ⟨v,hv,he⟩ := roots_positive_unit hr
  refine ⟨v,hv,?_⟩
  have he' : realRadicalExtension 1 x (x : ℂ)*realRadicalExtension d.e x (x : ℂ)=
      (v : ℂ)*unitValue (rootUnit bs) := by simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using he
  rw [Data.piExtension,eval_real]
  calc
    _ = ((d.P.eval x : ℝ) : ℂ)*(realRadicalExtension 1 x (x : ℂ)*realRadicalExtension d.e x (x : ℂ)) := by ring
    _ = _ := by rw [he']; ring
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs.y_positive_unit
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs.pi_positive_unit
