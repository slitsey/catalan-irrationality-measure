module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteGeometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityGeometry

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Complex Set
open scoped ComplexConjugate

 theorem cross_norm_bound (z w : ℂ) : |(z*conj w).im|≤‖z‖*(|w.re|+|w.im|) := by
  calc
    _ ≤ ‖z*conj w‖ := Complex.abs_im_le_norm _
    _ = ‖z‖*‖w‖ := by rw [norm_mul,Complex.norm_conj]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im w) (norm_nonneg z)

 theorem norm_prod_map_lower {α : Type*} (rs : List α) (f : α→ℂ) (ρ : ℝ) (hρ : 0≤ρ)
    (h : ∀r∈rs,ρ≤‖f r‖) : ρ^rs.length≤‖(rs.map f).prod‖ := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.length_cons,List.map_cons,List.prod_cons,norm_mul,pow_succ]
    have ht := ih (fun s hs=>h s (List.mem_cons_of_mem r hs))
    calc
      ρ^rs.length*ρ=ρ*ρ^rs.length := mul_comm _ _
      _ ≤ ‖f r‖*‖(rs.map f).prod‖ := mul_le_mul (h r (List.mem_cons_self)) ht (pow_nonneg hρ _) (norm_nonneg _)

namespace FiniteFactors
 theorem line_factor_bound (g : FiniteFactors) (h : g.Valid) (m : ℕ) (c t : ℝ) :
    g.η*|g.q-c|≤‖g.path m t-(c : ℂ)‖*(|g.q-g.ξ|+g.η) := by
  let w := upperTip g.ξ g.η-(g.q : ℂ)
  have he : ((g.path m t-(c : ℂ))*conj w).im= -(g.η*(g.q-c)) := by
    simp [path,w,upperTip,Complex.mul_im,Complex.mul_re]
    <;> ring
  have hb := cross_norm_bound (g.path m t-(c : ℂ)) w
  rw [he,abs_neg,abs_mul,abs_of_pos h.eta_pos] at hb
  simpa [w,upperTip,abs_of_pos h.eta_pos,abs_sub_comm] using hb

 theorem real_factor_lower (g : FiniteFactors) (h : g.Valid) (m : ℕ) (c t : ℝ)
    (ηlo Qhi gap ρ : ℚ) (hη : 0<ηlo) (hQ : 0<Qhi)
    (heta : (ηlo : ℝ)≤g.η) (hu : |g.q-g.ξ|+g.η≤(Qhi : ℝ))
    (hg : (gap : ℝ)≤|g.q-c|) (hr : ρ*Qhi≤ηlo*gap) :
    (ρ : ℝ)≤‖g.path m t-(c : ℂ)‖ := by
  have he := line_factor_bound g h m c t
  have hQr : 0<(Qhi : ℝ) := by exact_mod_cast hQ
  have hηr : 0<(ηlo : ℝ) := by exact_mod_cast hη
  have hc : (ρ : ℝ)*(Qhi : ℝ)≤(ηlo : ℝ)*(gap : ℝ) := by exact_mod_cast hr
  have hl : (ηlo : ℝ)*(gap : ℝ)≤g.η*|g.q-c| :=
    (mul_le_mul_of_nonneg_left hg hηr.le).trans (mul_le_mul_of_nonneg_right heta (abs_nonneg _))
  have hh := mul_le_mul_of_nonneg_left hu (norm_nonneg (g.path m t-(c : ℂ)))
  nlinarith
end FiniteFactors

namespace InfinityFactors
 theorem homogeneous_factor_bound (g : InfinityFactors) (m : ℕ) (r : ℂ) (t : ℝ) :
    |g.η-r.im|≤‖g.factor m r t‖*(|g.ξ-r.re-1|+|g.η-r.im|) := by
  let w := upperTip g.ξ g.η-r-1
  have he : (g.factor m r t*conj w).im= -(g.η-r.im) := by
    simp [factor,compactNum,compactDen,w,upperTip,Complex.mul_im,Complex.mul_re]
    <;> ring
  have hb := cross_norm_bound (g.factor m r t) w
  rw [he,abs_neg] at hb
  simpa [w,upperTip] using hb

 theorem homogeneous_factor_lower (g : InfinityFactors) (m : ℕ) (r : ℂ) (t : ℝ)
    (ηlo Qhi ρ : ℚ) (hQ : 0<Qhi)
    (hη : (ηlo : ℝ)≤|g.η-r.im|) (hu : |g.ξ-r.re-1|+|g.η-r.im|≤(Qhi : ℝ))
    (hr : ρ*Qhi≤ηlo) : (ρ : ℝ)≤‖g.factor m r t‖ := by
  have he := homogeneous_factor_bound g m r t
  have hQr : 0<(Qhi : ℝ) := by exact_mod_cast hQ
  have hc : (ρ : ℝ)*(Qhi : ℝ)≤(ηlo : ℝ) := by exact_mod_cast hr
  have hh := mul_le_mul_of_nonneg_left hu (norm_nonneg (g.factor m r t))
  nlinarith
end InfinityFactors

#print axioms FiniteFactors.real_factor_lower
#print axioms InfinityFactors.homogeneous_factor_lower
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
