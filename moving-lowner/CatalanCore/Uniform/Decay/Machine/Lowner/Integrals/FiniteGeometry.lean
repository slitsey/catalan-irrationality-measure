module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.GeometricRoots

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Complex Set

/-- Remaining roots/poles omit the selected endpoint, when it is exceptional.
This single factor format covers ordinary points, charges and real branch points. -/
structure FiniteFactors where
  ξ : ℝ
  η : ℝ
  A : ℝ
  q : ℝ
  roots : List ℝ
  poles : List ℝ
  atRoot : Bool
  atPole : Bool

namespace FiniteFactors

structure Valid (g : FiniteFactors) : Prop where
  eta_pos : 0<g.η
  A_pos : 0<g.A
  roots_separated : ∀r∈g.roots,g.q≠r
  poles_separated : ∀r∈g.poles,g.q≠r

noncomputable def path (g : FiniteFactors) (m : ℕ) (t : ℝ) : ℂ :=
  upperTip g.ξ g.η+(betaTime m t : ℂ)*((g.q : ℂ)-upperTip g.ξ g.η)
noncomputable def endpointFactor (m : ℕ) (t : ℝ) : ℂ := (1+(m : ℝ)*t : ℝ)
noncomputable def linearProduct (rs : List ℝ) (z : ℂ) : ℂ := (rs.map fun r : ℝ=>z-(r : ℂ)).prod

noncomputable def radicand (g : FiniteFactors) (m : ℕ) (t : ℝ) : ℂ :=
  (g.A : ℂ)*((g.q : ℂ)-upperTip g.ξ g.η)*
    (if g.atRoot then upperTip g.ξ g.η-(g.q : ℂ) else 1)*
    (betaTipFactor m t : ℂ)*(if g.atRoot then endpointFactor m t else 1)*
    (g.path m t-lowerTip g.ξ g.η)*linearProduct g.roots (g.path m t)

noncomputable def denominator (g : FiniteFactors) (m : ℕ) (t : ℝ) : ℂ :=
  2*(if g.atPole then upperTip g.ξ g.η-(g.q : ℂ) else 1)*
    (if g.atPole then endpointFactor m t else 1)*linearProduct g.poles (g.path m t)

noncomputable def radical (g : FiniteFactors) (m : ℕ) (t : ℝ) : ℂ :=
  (Complex.sqrt (g.A : ℂ)*Complex.sqrt ((g.q : ℂ)-upperTip g.ξ g.η)*
    (if g.atRoot then Complex.sqrt (upperTip g.ξ g.η-(g.q : ℂ)) else 1))*
    Complex.sqrt (betaTipFactor m t : ℂ)*(if g.atRoot then Complex.sqrt (endpointFactor m t) else 1)*
    Complex.sqrt (g.path m t-lowerTip g.ξ g.η)*realRootProduct g.roots (g.path m t)

 theorem radical_square (g : FiniteFactors) (m : ℕ) (t : ℝ) : g.radical m t^2=g.radicand m t := by
  have hc : (if g.atRoot then Complex.sqrt (upperTip g.ξ g.η-(g.q : ℂ)) else 1)^2=
      (if g.atRoot then upperTip g.ξ g.η-(g.q : ℂ) else 1) := by split <;> simp [complexSqrt_square]
  have hl : (if g.atRoot then Complex.sqrt (endpointFactor m t) else 1)^2=
      (if g.atRoot then endpointFactor m t else 1) := by split <;> simp [complexSqrt_square]
  simp only [radical,mul_pow,complexSqrt_square,hc,hl,realRootProduct_square,radicand,linearProduct]

 theorem path_continuous (g : FiniteFactors) (m : ℕ) : Continuous (g.path m) := by
  exact continuous_const.fun_add ((Complex.continuous_ofReal.comp (betaTime_continuous m)).fun_mul continuous_const)

 theorem path_im (g : FiniteFactors) (m : ℕ) (t : ℝ) : (g.path m t).im=g.η*(1-betaTime m t) := by
  simp [path,upperTip,Complex.mul_im]
  <;> ring

 theorem Valid.path_im_nonneg {g : FiniteFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) : 0≤(g.path m t).im := by
  rw [path_im]
  exact mul_nonneg h.eta_pos.le (by linarith [(betaTime_mem_Icc m hm ht).2])

 theorem path_one (g : FiniteFactors) (m : ℕ) (hm : 0<m) : g.path m 1=(g.q : ℂ) := by
  simp [path,betaTime_one m hm]

 theorem Valid.path_ne_real {g : FiniteFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    {t r : ℝ} (ht : t∈Icc (0 : ℝ) 1) (hr : g.q≠r) : g.path m t≠(r : ℂ) := by
  by_cases he : t=1
  · subst t
    rw [path_one g m hm]
    exact_mod_cast hr
  · have hu : 0<1-t := by have ht1 := (lt_or_eq_of_le ht.2).resolve_right he; linarith
    have hf : 0<1+(m : ℝ)*t := by have hn:=mul_nonneg (Nat.cast_nonneg m) ht.1; linarith
    have hp : 0<1-betaTime m t := by
      unfold betaTime
      simpa only [sub_sub_cancel] using mul_pos (pow_pos hu m) hf
    have hi : 0<(g.path m t).im := by rw [path_im]; exact mul_pos h.eta_pos hp
    intro hz
    rw [hz,Complex.ofReal_im] at hi
    exact lt_irrefl _ hi

 theorem Valid.path_sub_lower_im {g : FiniteFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) : 0<(g.path m t-lowerTip g.ξ g.η).im := by
  have hi := h.path_im_nonneg m hm ht
  simp only [lowerTip,Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
    Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_add,zero_sub] at *
  linarith [h.eta_pos]

 theorem endpointFactor_pos (m : ℕ) {t : ℝ} (ht : 0≤t) : 0<(endpointFactor m t).re := by
  unfold endpointFactor
  simp only [Complex.ofReal_re]
  positivity

 theorem endpointFactor_continuous (m : ℕ) : Continuous (endpointFactor m) := by unfold endpointFactor; fun_prop

 theorem linearProduct_ne_zero (rs : List ℝ) (z : ℂ) (h : ∀r∈rs,z≠(r : ℂ)) : linearProduct rs z≠0 := by
  unfold linearProduct
  apply List.prod_ne_zero
  intro hv
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hv
  exact sub_ne_zero.mpr (h r hr) he

 theorem linearProduct_continuous (rs : List ℝ) : Continuous (linearProduct rs) := by
  induction rs with
  | nil => change Continuous (fun _ : ℂ=>(1 : ℂ)); exact continuous_const
  | cons r rs ih =>
    change Continuous (fun z : ℂ=>(z-(r : ℂ))*linearProduct rs z)
    exact (continuous_id.sub continuous_const).fun_mul ih

end FiniteFactors
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals

