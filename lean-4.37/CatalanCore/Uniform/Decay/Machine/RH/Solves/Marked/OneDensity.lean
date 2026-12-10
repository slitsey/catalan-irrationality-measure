module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OnePolynomial

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

noncomputable def oneScale (H N : ℕ) (t z : ℂ) : ℂ :=
  -(Real.pi * Complex.I * t / 2) * (z - 1) ^ H / z ^ N

noncomputable def oneCoefficients (H G N : ℕ) (t k z : ℂ) : Fin 4 → ℂ :=
  ![oneScale H N t z * (k - 1) * oneOdd G z,
    oneScale (H - 1) N t z * (1 + k) * oneEven G z / (z + 1),
    oneScale H N t z * (1 - k) * oneEven G z,
    -oneScale H N t z * (1 + k) * oneOdd G z]

theorem oneScale_factor {H : ℕ} (hH : 1 ≤ H) (N : ℕ) (t z : ℂ) :
    oneScale H N t z = (z - 1) * oneScale (H - 1) N t z := by
  have hn : H = (H - 1) + 1 := by omega
  unfold oneScale
  conv_lhs => rw [hn, pow_succ]
  ring

theorem oneScale_analytic (H N : ℕ) (t : ℂ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (oneScale H N t) z := by
  exact (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow H)).div
    (analyticAt_id.pow N) (pow_ne_zero N hz)

theorem oneCoefficients_analytic (H G N : ℕ) (t k : ℂ) {z : ℂ}
    (hz : z ≠ 0) (hzp : z ≠ -1) (a : Fin 4) :
    AnalyticAt ℂ (fun w => oneCoefficients H G N t k w a) z := by
  have hE := (one_polynomials_analytic G z).1
  have hO := (one_polynomials_analytic G z).2
  fin_cases a
  · exact ((oneScale_analytic H N t hz).mul analyticAt_const).mul hO
  · exact (((oneScale_analytic (H - 1) N t hz).mul analyticAt_const).mul hE).div
      (analyticAt_id.add analyticAt_const) (by intro h; apply hzp; linear_combination h)
  · exact ((oneScale_analytic H N t hz).mul analyticAt_const).mul hE
  · exact (((oneScale_analytic H N t hz).neg).mul analyticAt_const).mul hO

theorem one_row_factor_scale (p : Beta.Tuple) (t : ℂ) {z : ℂ} (hz : z ≠ 0)
    (hh : 0 ≤ p.h) (hN : 0 ≤ p.C + p.h) :
    oneRowFactor p z * (-t / 4) = oneScale p.h.toNat (p.C + p.h).toNat t z / Beta.sq z := by
  have hH : (p.h.toNat : ℤ) = p.h := Int.toNat_of_nonneg hh
  have hNN : ((p.C + p.h).toNat : ℤ) = p.C + p.h := Int.toNat_of_nonneg hN
  have hbase : (1 : ℂ) - 1 / z = (z - 1) / z := by field_simp [hz]
  have hp : ((1 - 1 / z) ^ p.h) * z ^ (-p.C) =
      (z - 1) ^ p.h.toNat / z ^ (p.C + p.h).toNat := by
    rw [hbase]
    calc
      ((z - 1) / z) ^ p.h * z ^ (-p.C) = (z - 1) ^ p.h * (z ^ (-p.h) * z ^ (-p.C)) := by
        simp only [div_zpow, zpow_neg]
        ring
      _ = (z - 1) ^ p.h * z ^ (-(p.C + p.h)) := by
        rw [← zpow_add₀ hz]
        rw [show -p.h + -p.C = -(p.C + p.h) by ring]
      _ = _ := by
        have hpH : (z - 1) ^ p.h = (z - 1) ^ p.h.toNat := by
          simpa only [zpow_natCast] using (congrArg (fun n : ℤ => (z - 1) ^ n) hH).symm
        have hpN : z ^ (-(p.C + p.h)) = (z ^ (p.C + p.h).toNat)⁻¹ := by
          simpa only [zpow_neg, zpow_natCast] using (congrArg (fun n : ℤ => z ^ (-n)) hNN).symm
        rw [hpH, hpN, div_eq_mul_inv]
  unfold oneRowFactor oneScale
  rw [hp]
  ring

theorem one_physical_row_densities (p : Beta.Tuple) (hp : p.Adm) (t k : ℂ)
    {z : ℂ} (hz : z.im ≠ 0) :
    oneRowDensityA p t k z = oneCoefficients p.h.toNat p.g.toNat (p.C + p.h).toNat t k z 0 +
      Beta.sq z * oneCoefficients p.h.toNat p.g.toNat (p.C + p.h).toNat t k z 1 ∧
    oneRowDensityB p t k z = oneCoefficients p.h.toNat p.g.toNat (p.C + p.h).toNat t k z 2 +
      Beta.sq z * oneCoefficients p.h.toNat p.g.toNat (p.C + p.h).toNat t k z 3 := by
  obtain ⟨hn, hg, hgn, hb, hq, hh, hC⟩ := hp
  have hz0 : z ≠ 0 := by intro h; simpa [h] using hz
  have hz1 : z ≠ 1 := by intro h; simpa [h] using hz
  have hzp : z + 1 ≠ 0 := by intro h; have hi := congrArg Complex.im h; simp at hi; exact hz hi
  have hs0 := Beta.sq_ne_zero_offReal hz
  have hH : 1 ≤ p.h.toNat := by omega
  have hgN : (p.g.toNat : ℤ) = p.g := Int.toNat_of_nonneg hg
  have hN : 0 ≤ p.C + p.h := by omega
  have hpre := one_preimage_negative_powers p.g.toNat z
  have hfac := one_row_factor_scale p t hz0 (by omega) hN
  have hscale := oneScale_factor hH (p.C + p.h).toNat t z
  have hs : Beta.sq z ^ 2 = (z - 1) * (z + 1) := by rw [Beta.sq_squared]; ring
  have ha : oneRowDensityA p t k z =
      (oneRowFactor p z * (-t / 4)) * (Beta.z₂ z ^ (-p.g) + k * Beta.z₁ z ^ (-p.g)) := by
    unfold oneRowDensityA
    ring
  have hb' : oneRowDensityB p t k z =
      Beta.sq z * (oneRowFactor p z * (-t / 4)) * (Beta.z₂ z ^ (-p.g) - k * Beta.z₁ z ^ (-p.g)) := by
    unfold oneRowDensityB
    ring
  rw [hgN] at hpre
  constructor
  · rw [ha, hfac, hpre.1, hpre.2]
    change _ = oneScale p.h.toNat (p.C + p.h).toNat t z * (k - 1) * oneOdd p.g.toNat z +
      Beta.sq z * (oneScale (p.h.toNat - 1) (p.C + p.h).toNat t z * (1 + k) * oneEven p.g.toNat z / (z + 1))
    rw [hscale]
    field_simp [hs0, hzp]
    ring_nf
    simp only [Beta.sq_squared]
    ring
  · rw [hb', hfac, hpre.1, hpre.2]
    change _ = oneScale p.h.toNat (p.C + p.h).toNat t z * (1 - k) * oneEven p.g.toNat z +
      Beta.sq z * (-oneScale p.h.toNat (p.C + p.h).toNat t z * (1 + k) * oneOdd p.g.toNat z)
    field_simp [hs0]
    ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
