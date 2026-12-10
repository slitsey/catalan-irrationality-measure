module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroExact
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroDensity
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroRawBounds

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix Metric
open scoped Matrix.Norms.Operator

theorem zeroPolynomial_eq_zpow (b q : ℤ) (hb : 0 ≤ b) (hq : 0 ≤ q) (z : ℂ) :
    zeroPolynomial b.toNat q.toNat z = z ^ b * (1 - z) ^ q := by
  have hB : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
  have hQ : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
  unfold zeroPolynomial
  rw [← zpow_natCast z b.toNat, ← zpow_natCast (1 - z) q.toNat, hB, hQ]

/-- The truncated column primitive gives an exact raw zero chart for each admissible tuple. -/
theorem zero_physical_frame {p : Beta.Tuple} (hp : p.Adm) (t k : ℂ)
    {R ρ : ℝ} (hR : 0 < R) (hρ1 : ρ < 1) (hρR : ρ < R) :
    ZeroFrame (ball (0 : ℂ) ρ) p t k (zeroRaw (zeroDensity R p.b.toNat p.q.toNat)) := by
  obtain ⟨hn, hg, hgn, hb, hq, hh, hC⟩ := hp
  have hB : 0 < p.b.toNat := by omega
  have hb0 : 0 ≤ p.b := le_trans zero_le_one hb
  have hq0 : 0 ≤ p.q := le_trans zero_le_one hq
  have hpoly := zeroPolynomial_eq_zpow p.b p.q hb0 hq0
  have hfi := zeroDensity_integrable R p.b.toNat p.q.toNat
  refine ⟨isOpen_ball, ?_, fun z _ _ => zeroRaw_unit _ z,
    (zeroRaw_holo hfi).mono (fun _ hz => hz.2), ?_, ?_⟩
  · constructor <;> intro hmem <;> have hlt : (1 : ℝ) < ρ := by simpa [mem_ball, dist_eq_norm] using hmem
    all_goals linarith
  · intro x hx hx0
    have habs : |x| < ρ := by simpa [mem_ball, dist_eq_norm, Complex.norm_real, Real.norm_eq_abs] using hx
    obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
    have hx1 : x < 1 := hhi.trans hρ1
    have hxR : x < R := hhi.trans hρR
    have hxn : -1 < x := by linarith
    have hfun : (fun z : ℂ => if x < 0 then 0 else z ^ p.b * (1 - z) ^ p.q) =
        fun z => if x < 0 then 0 else zeroPolynomial p.b.toNat p.q.toNat z := by
      funext z
      split_ifs
      · rfl
      · exact (hpoly z).symm
    have hqa : AnalyticAt ℂ (fun z : ℂ => if x < 0 then 0 else z ^ p.b * (1 - z) ^ p.q) (x : ℂ) := by
      rw [hfun]
      by_cases hneg : x < 0
      · simpa only [if_pos hneg] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) x)
      · simpa only [if_neg hneg] using zeroPolynomial_analytic p.b.toNat p.q.toNat (x : ℂ)
    apply zeroRaw_germ hfi p t k hxn hx1 hqa
    by_cases hneg : x < 0
    · simpa only [if_pos hneg] using zeroDensity_negative R p.b.toNat p.q.toNat hneg
    · have hpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hx0)
      filter_upwards [zeroDensity_positive R p.b.toNat p.q.toNat hpos hxR] with s hs
      rw [hs, if_neg hneg]
      exact hpoly _
  · intro _
    exact zeroRaw_bounded_of_primitive (zeroPrimitive_bounded hR hB p.q.toNat)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
