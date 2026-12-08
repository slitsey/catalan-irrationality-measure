module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Residue

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Filter Topology

private theorem analytic_unit_order {f : ℂ → ℂ} {j : ℂ}
    (hf : AnalyticAt ℂ f j) (h0 : f j ≠ 0) : meromorphicOrderAt f j = 0 := by
  rw [hf.meromorphicOrderAt_eq,hf.analyticOrderAt_eq_zero.mpr h0]
  rfl

theorem meromorphic_order_of_factor {f U : ℂ → ℂ} {j : ℂ} {m : ℕ}
    (hU : AnalyticAt ℂ U j) (hU0 : U j ≠ 0)
    (he : f =ᶠ[𝓝 j] (fun w => (w-j)^m*U w)) :
    meromorphicOrderAt f j = (m : WithTop ℤ) := by
  rw [meromorphicOrderAt_congr (he.filter_mono nhdsWithin_le_nhds)]
  have hm : MeromorphicAt (fun w : ℂ => (w-j)^m) j := by fun_prop
  change meromorphicOrderAt ((fun w : ℂ => (w-j)^m)*U) j = _
  rw [meromorphicOrderAt_mul hm hU.meromorphicAt]
  change meromorphicOrderAt ((fun w : ℂ => w-j)^m) j+meromorphicOrderAt U j = _
  rw [meromorphicOrderAt_pow_id_sub_const,analytic_unit_order hU hU0,add_zero]

theorem squared_quotient_order_of_add_ne_zero {n y e : ℂ → ℂ} {j : ℂ} {m : ℤ}
    (hn : AnalyticAt ℂ n j) (hy : AnalyticAt ℂ y j) (he : MeromorphicAt e j)
    (hu : n j+y j ≠ 0) (ho : meromorphicOrderAt e j = (m : WithTop ℤ)) :
    meromorphicOrderAt (fun w => (n w+y w)^2/e w) j = (-m : WithTop ℤ) := by
  change meromorphicOrderAt (((n+y)^2)/e) j = _
  rw [meromorphicOrderAt_div ((hn.add hy).pow 2).meromorphicAt he,
    analytic_unit_order ((hn.add hy).pow 2) (pow_ne_zero _ hu),ho,zero_sub]

theorem squared_quotient_order_of_sub_ne_zero {n y e : ℂ → ℂ} {j : ℂ} {m : ℤ}
    (hn : AnalyticAt ℂ n j) (hy : AnalyticAt ℂ y j) (he : MeromorphicAt e j)
    (hu : n j-y j ≠ 0) (ho : meromorphicOrderAt e j = (m : WithTop ℤ))
    (hs : ∀ᶠ w in 𝓝 j, n w^2-y w^2=e w) :
    meromorphicOrderAt (fun w => (n w+y w)^2/e w) j = (m : WithTop ℤ) := by
  have hEq : (fun w => (n w+y w)^2/e w) =ᶠ[𝓝 j]
      (fun w => e w/(n w-y w)^2) := by
    filter_upwards [hs,(hn.sub hy).continuousAt.eventually_ne hu] with w hw hwu
    change n w-y w ≠ 0 at hwu
    have hfac : (n w+y w)*(n w-y w) = e w := by linear_combination hw
    by_cases he0 : e w = 0
    · have hp : n w+y w = 0 := (mul_eq_zero.mp (hfac.trans he0)).resolve_right hwu
      simp only [he0,hp,zero_pow (by decide : 2 ≠ 0),zero_div]
    · field_simp [he0,hwu]
      linear_combination (n w^2-y w^2+e w)*hw
  rw [meromorphicOrderAt_congr (hEq.filter_mono nhdsWithin_le_nhds)]
  change meromorphicOrderAt (e/((n-y)^2)) j = _
  rw [meromorphicOrderAt_div he ((hn.sub hy).pow 2).meromorphicAt,
    analytic_unit_order ((hn.sub hy).pow 2) (pow_ne_zero _ hu),sub_zero,ho]

#print axioms meromorphic_order_of_factor
#print axioms squared_quotient_order_of_add_ne_zero
#print axioms squared_quotient_order_of_sub_ne_zero

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
