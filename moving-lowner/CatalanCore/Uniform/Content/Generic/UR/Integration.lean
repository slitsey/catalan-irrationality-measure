module

public import CatalanCore.Uniform.Content.Generic.UR.IntegrationCells
public import CatalanCore.Uniform.Content.Generic.UR.IntegrationTail
public import CatalanCore.Uniform.Content.Generic.UR.IntegrationPrimes

@[expose] public section

/-!
# C44 `ur_integration` (R5, Theorem UR step 9, with the tail)

`ur_integration`: for the read-off exponents `c_p` of a point form,
`n⁻² Σ_{p ≤ n x_max⁻¹} c_p log p → φ(M)⁻¹ Σ_{r ∈ (ℤ/M)ˣ} ∫_0^{x_max} Φ_r(x) dx + Σ_{p ∈ 𝒮} λ_p log p`,
and the limit lies in `ℚ + Σ ℚ log q + Σ ℚ ψ(r) + Σ ℚ ψ′(r)` (`closedForm`; `ψ` = `Complex.digamma`
on `ℝ` as in C09).

Inputs (the data of the statement, none a deliverable theorem):
* `CellData Φ_r`: rational breakpoints (finite on windows) and `Φ_r` affine with rational
  coefficients between them (WF and the normaliser prove this; the breakpoints are
  `cellBreaks F P dec` of `IntegrationCells`);
* `TailData`: Theorem T's covariant form `A(k) + B(k)/u` near `x = 0` (Theorem T parts 1–2, from
  translation-covariant rows, produce it; they are not part of this file);
* the exceptional primes (C04): `F`, `p² ≤ L n`, with `c_p log p ≤ C n log(n+1)`;
* the special primes `𝒮` with rational rates `λ_p` (C48): `c_p / n² → λ_p`.
Uses `prime_sum_to_integral_small_excluded` (C03 + C04) through `ur_prime_limit`.
-/

set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology Interval

namespace CatalanCore.Uniform.Content.Generic.UR

lemma inv_image_Ioi {a : ℝ} (ha : 0 < a) : (fun x : ℝ => x⁻¹) '' Ioi a = Ioo 0 (1 / a) := by
  ext y
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : 0 < x := lt_trans ha hx
    refine ⟨by positivity, ?_⟩
    rw [one_div]; exact inv_strictAnti₀ ha hx
  · rintro ⟨h0, h1⟩
    refine ⟨y⁻¹, ?_, inv_inv y⟩
    rw [one_div] at h1
    exact (lt_inv_comm₀ ha h0).mpr h1

theorem integrableOn_Ioo_of_inv {a : ℝ} (ha : 0 < a) {Φ : ℝ → ℝ}
    (h : IntegrableOn (fun u : ℝ => Φ (1 / u) / u ^ 2) (Ioi a)) :
    IntegrableOn Φ (Ioo 0 (1 / a)) := by
  rw [← inv_image_Ioi ha]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi a) (f := fun x : ℝ => x⁻¹)
    (f' := fun x : ℝ => -(x ^ 2)⁻¹) measurableSet_Ioi
    (fun x hx => (hasDerivAt_inv (lt_trans ha hx).ne').hasDerivWithinAt)
    (fun x hx y hy hxy => by simpa using hxy) Φ]
  refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
  have hu0 : 0 < u := lt_trans ha hu
  simp only [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < (u ^ 2)⁻¹), one_div]
  ring

/-- **One class: the cell sum plus the tail.**  `∫_0^{x_max} Φ ∈ ℚ + Σ ℚ ψ + Σ ℚ ψ′`: the cells
`[1/K, x_max]` give a rational number (`cell_integral`) and `(0, 1/K]` the tail (`tail_integral_mem`). -/
theorem class_integral_mem {Φ : ℝ → ℝ} (cd : CellData Φ) {xmax : ℚ} (hx : 0 < xmax) {K : ℕ}
    (hK1 : 1 ≤ K) (hK : 1 / (K : ℚ) ≤ xmax) (td : TailData (fun u : ℝ => Φ (1 / u)) K)
    (hint : IntegrableOn (fun u : ℝ => Φ (1 / u) / u ^ 2) (Ioi (1 / (xmax : ℝ)))) :
    ∫ x in Ioo 0 (xmax : ℝ), Φ x ∈ closedForm := by
  have hxR : (0 : ℝ) < xmax := by exact_mod_cast hx
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK1
  have ha : (0 : ℝ) < 1 / (xmax : ℝ) := by positivity
  have hKR : 1 / (K : ℝ) ≤ xmax := by
    have := Rat.cast_le (K := ℝ) |>.mpr hK
    push_cast at this; exact this
  have haK : 1 / (xmax : ℝ) ≤ K := by
    rw [div_le_iff₀ hxR]
    rw [div_le_iff₀ hK0] at hKR
    linarith
  have hintK : IntegrableOn (fun u : ℝ => Φ (1 / u) / u ^ 2) (Ioi (K : ℝ)) :=
    hint.mono_set (Ioi_subset_Ioi haK)
  have hIx : IntegrableOn Φ (Ioo 0 (xmax : ℝ)) := by
    have := integrableOn_Ioo_of_inv ha hint
    rwa [one_div_one_div] at this
  have hIK : IntegrableOn Φ (Ioo 0 (1 / (K : ℝ))) :=
    hIx.mono_set (Ioo_subset_Ioo_right hKR)
  have hc0 : (0 : ℝ) < 1 / (K : ℝ) := by positivity
  -- the tail
  have htail : ∫ x in Ioo 0 (1 / (K : ℝ)), Φ x ∈ closedForm := by
    rw [← integral_Ioi_comp_inv hK0 Φ]
    exact tail_integral_mem td hK1 hintK
  -- the cells
  have hcell : ∃ q : ℚ, ∫ x in (1 / (K : ℝ))..(xmax : ℝ), Φ x = q := by
    obtain ⟨S, hS⟩ : ∃ S : Finset ℝ, ∀ b ∈ cd.brk, (((1 / (K : ℚ) : ℚ) : ℝ)) < b → b < xmax → b ∈ S := by
      refine ⟨(cd.fin (1 / (K : ℝ)) (xmax : ℝ) hc0).toFinset, fun b hb h1 h2 => ?_⟩
      rw [Set.Finite.mem_toFinset]
      refine ⟨hb, ?_, h2.le⟩
      push_cast at h1; exact h1.le
    have := (cell_integral cd S.card (1 / (K : ℚ)) xmax (by positivity) hK S le_rfl hS).2
    push_cast at this
    exact this
  obtain ⟨q, hq⟩ := hcell
  have hI1 : IntervalIntegrable Φ volume 0 (1 / (K : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hc0.le).mpr hIK
  have hI2 : IntervalIntegrable Φ volume (1 / (K : ℝ)) (xmax : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hKR).mpr
      (hIx.mono_set (Ioo_subset_Ioo_left hc0.le))
  have hsplit : ∫ x in Ioo 0 (xmax : ℝ), Φ x =
      (∫ x in Ioo 0 (1 / (K : ℝ)), Φ x) + ∫ x in (1 / (K : ℝ))..(xmax : ℝ), Φ x := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hxR.le,
      ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, 
      intervalIntegral.integral_of_le hc0.le, integral_Ioc_eq_integral_Ioo]
  rw [hsplit, hq]
  exact Submodule.add_mem _ htail (rat_mem_closedForm q)

/-- **C44 `ur_integration`** (R5, Theorem UR step 9, with the tail).

Setting: `x = p/n`, `x_max = 1/a` rational, `M` the modulus.  For each unit class `r (M)` a density
`Φ_r = max_g φ_g(·; r)` with `CellData` (affine with rational coefficients between rational
breakpoints finite on windows `x ≥ lo > 0`) and `TailData` on `(0, 1/K]` (periodic in `u = 1/x`
with polynomial covariance), `|Φ_r| ≤ C₀`.  The read-off exponents `c_p` satisfy
`|c_p - n Φ(p/n)| ≤ B (n/p)²` off the exceptional primes (`F`, `𝒮`, `p² ≤ L n`), `|c_p| log p ≤ C n log(n+1)`
on them, and `c_p/n² → λ_p` (`λ_p` rational) on the special primes `𝒮 ∋ p | M`.  Then
`n⁻² Σ_{p ≤ n x_max⁻¹...} c_p log p → φ(M)⁻¹ Σ_r ∫_0^{x_max} Φ_r + Σ_{p ∈ 𝒮} λ_p log p`, and the limit lies
in `closedForm = ℚ + Σ ℚ log q + Σ ℚ ψ(r) + Σ ℚ ψ′(r)` (`ψ = Complex.digamma` on `ℝ`). -/
theorem ur_integration (M : ℕ) [NeZero M] {xmax : ℚ} (hx : 0 < xmax) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : 1 / (K : ℚ) ≤ xmax)
    {Φ : ZMod M → ℝ → ℝ} (cds : ∀ r : ZMod M, IsUnit r → CellData (Φ r))
    (tds : ∀ r : ZMod M, IsUnit r → TailData (fun u : ℝ => Φ r (1 / u)) K) {C₀ : ℝ}
    (hbd : ∀ r : ZMod M, IsUnit r → ∀ x : ℝ, 0 < x → x ≤ xmax → |Φ r x| ≤ C₀)
    (cp : ℕ → ℕ → ℝ) (𝒮 : Finset ℕ) (lam : ℕ → ℝ) (h𝒮 : ∀ p ∈ 𝒮, p.Prime)
    (hdvd : ∀ p : ℕ, p.Prime → p ∣ M → p ∈ 𝒮)
    (hlam : ∀ p ∈ 𝒮, Tendsto (fun n : ℕ => cp n p / (n : ℝ) ^ 2) atTop (𝓝 (lam p)))
    (hlamQ : ∀ p ∈ 𝒮, ∃ q : ℚ, lam p = q)
    (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) {L C Berr : ℝ}
    (hL : 0 < L) (hC : 0 ≤ C) (hB : 0 ≤ Berr)
    (hbulk : ∀ n p : ℕ, p.Prime → p ∉ 𝒮 → p ∉ F → L * n < (p : ℝ) ^ 2 →
      (p : ℝ) ≤ n * xmax → |cp n p - n * Φ (p : ZMod M) ((p : ℝ) / n)| ≤ Berr * ((n : ℝ) / p) ^ 2)
    (hexc : ∀ n p : ℕ, p.Prime → p ∉ 𝒮 → (p ∈ F ∨ (p : ℝ) ^ 2 ≤ L * n) → (p : ℝ) ≤ n * xmax →
      |cp n p| * Real.log p ≤ C * ((n : ℝ) * Real.log ((n : ℝ) + 1))) :
    Tendsto (contentSum (1 / (xmax : ℝ)) cp) atTop
      (𝓝 ((M.totient : ℝ)⁻¹ * (∑ r ∈ unitClasses M, (∫ x in Ioo 0 (xmax : ℝ), Φ r x)) +
        ∑ p ∈ 𝒮, lam p * Real.log (p : ℝ))) ∧
    (M.totient : ℝ)⁻¹ * (∑ r ∈ unitClasses M, (∫ x in Ioo 0 (xmax : ℝ), Φ r x)) +
        ∑ p ∈ 𝒮, lam p * Real.log (p : ℝ) ∈ closedForm := by
  have hxR : (0 : ℝ) < xmax := by exact_mod_cast hx
  have ha : (0 : ℝ) < 1 / (xmax : ℝ) := by positivity
  have h1a : 1 / (1 / (xmax : ℝ)) = xmax := one_div_one_div _
  have hn : ∀ n : ℕ, (n : ℝ) / (1 / (xmax : ℝ)) = n * xmax := fun n => by
    field_simp
  obtain ⟨hint, hlim⟩ := ur_prime_limit M ha cds (C₀ := C₀)
    (fun r hr x hx0 hxa => hbd r hr x hx0 (by rwa [h1a] at hxa))
    cp 𝒮 lam h𝒮 hdvd hlam F hF hL hC hB
    (fun n p hp hpS hpF hps hpa => hbulk n p hp hpS hpF hps (by rwa [hn] at hpa))
    (fun n p hp hpS hpFS hpa => hexc n p hp hpS hpFS (by rwa [hn] at hpa))
  rw [h1a] at hlim
  refine ⟨hlim, ?_⟩
  have h1 : (∑ r ∈ unitClasses M, (∫ x in Ioo 0 (xmax : ℝ), Φ r x)) ∈ closedForm := by
    refine Submodule.sum_mem _ (fun r hr => ?_)
    have hru := (mem_unitClasses M r).mp hr
    exact class_integral_mem (cds r hru) hx hK1 hK (tds r hru) (hint r hru)
  have h2 := rat_mul_mem_closedForm ((M.totient : ℚ)⁻¹) h1
  have h3 : ∑ p ∈ 𝒮, lam p * Real.log (p : ℝ) ∈ closedForm := by
    refine Submodule.sum_mem _ (fun p hp => ?_)
    obtain ⟨q, hq⟩ := hlamQ p hp
    rw [hq]
    exact rat_mul_mem_closedForm q (log_mem_closedForm p)
  have h4 := Submodule.add_mem _ h2 h3
  push_cast at h4
  exact h4

end CatalanCore.Uniform.Content.Generic.UR

#print axioms CatalanCore.Uniform.Content.Generic.UR.ur_integration
