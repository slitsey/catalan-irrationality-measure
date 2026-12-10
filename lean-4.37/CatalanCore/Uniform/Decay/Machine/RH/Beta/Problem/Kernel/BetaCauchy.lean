module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Kernel.DualRow
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.PairingOne

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel
open MeasureTheory Matrix Set Filter Topology Bornology

noncomputable def betaCauchy (p : Tuple) (c : ℕ) (z : ℂ) : ℂ :=
  cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal (Step.betaMonomial p c) z
noncomputable def betaMomentTuple (p : Tuple) (c : ℕ) : Tuple := {p with b := p.b+(c : ℤ)}

theorem betaMomentTuple_adm {p : Tuple} (hp : p.Adm) (c : ℕ) : (betaMomentTuple p c).Adm := by
  rcases hp with ⟨hn,hg,h2g,hb,hq,hh,hC⟩
  exact ⟨hn,hg,h2g,by dsimp [betaMomentTuple]; omega,hq,hh,hC⟩

theorem betaMonomial_eq_constantDensity {p : Tuple} (hp : p.Adm) (c : ℕ) :
    Step.betaMonomial p c = constantDensity (betaMomentTuple p c) := by
  have hb : 0 ≤ p.b := by have hh := hp.2.2.2.1; omega
  have hbN := Int.toNat_of_nonneg hb
  have hbN' := Int.toNat_of_nonneg (show 0 ≤ p.b+(c : ℤ) by omega)
  have he : (p.b+(c : ℤ)).toNat = p.b.toNat+c := by omega
  funext s
  simp only [Step.betaMonomial,constantDensity,betaMomentTuple,he]

theorem betaCauchy_eq_constantColumn {p : Tuple} (hp : p.Adm) (c : ℕ) (z : ℂ) :
    betaCauchy p c z = (2 * Real.pi * Complex.I) * constantColumn (betaMomentTuple p c) z := by
  unfold betaCauchy constantColumn
  rw [betaMonomial_eq_constantDensity hp c]
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero,Complex.I_ne_zero]
  field_simp

theorem betaCauchy_zero (p : Tuple) (z : ℂ) :
    betaCauchy p 0 z = (2 * Real.pi * Complex.I) * constantColumn p z := by
  have hf : Step.betaMonomial p 0 = constantDensity p := by
    funext s
    simp only [Step.betaMonomial,constantDensity,Nat.add_zero]
  unfold betaCauchy constantColumn
  rw [hf]
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero,Complex.I_ne_zero]
  field_simp

theorem betaCauchy_recurrence (p : Tuple) (c : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    betaCauchy p (c+1) z = z*betaCauchy p c z + Step.betaMoment p c := by
  have hm : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Step.betaMonomial p (c+1) s = ((s : ℂ)-0)*Step.betaMonomial p c s := by
    apply ae_of_all
    intro s
    simp only [Step.betaMonomial,sub_zero,show p.b.toNat+(c+1)=p.b.toNat+c+1 by omega,pow_succ]
    push_cast
    ring
  have hs : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), |z.im| ≤ ‖(s : ℂ)-z‖ := by
    apply ae_of_all
    intro s
    simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] using Complex.abs_im_le_norm ((s : ℂ)-z)
  have hh := Step.cauchyAlong_affine Complex.continuous_ofReal.aestronglyMeasurable
    (Step.integrable_betaMonomial p c) 0 hm (abs_pos.mpr hz) hs
  simpa only [betaCauchy,Step.betaMoment,sub_zero] using hh

theorem betaCauchy_pole_vanish {p : Tuple} (hp : p.Adm) (c : ℕ) :
    Tendsto (fun z : ℂ => (z-1)*betaCauchy p c z)
      (𝓝 (1 : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  obtain ⟨B,hB⟩ := constantColumn_local_bound (betaMomentTuple_adm hp c)
  have hb : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), ‖z‖ < 3 :=
    continuous_norm.continuousAt.eventually (isOpen_Iio.eventually_mem (by norm_num : ‖(1 : ℂ)‖ < 3))
  have ht := pole_vanish_of_norm_bound (c := 1) (C := B) (f := constantColumn (betaMomentTuple p c)) (by
    simp only [Complex.ofReal_one]
    filter_upwards [hb] with z hz hi
    exact hB z hi hz)
  have hh := ht.const_mul (2 * Real.pi * Complex.I : ℂ)
  simp only [mul_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall (fun z => by
    change (2 * Real.pi * Complex.I : ℂ)*((z-1)*constantColumn (betaMomentTuple p c) z) = (z-1)*betaCauchy p c z
    rw [betaCauchy_eq_constantColumn hp]
    ring)

theorem cauchyAlong_neg {X : Type*} [MeasurableSpace X] (μ : Measure X) (ψ f : X → ℂ) (z : ℂ) :
    cauchyAlong μ ψ (fun s => -f s) z = -cauchyAlong μ ψ f z := by
  unfold cauchyAlong
  simp only [neg_mul, integral_neg]

theorem betaCauchy_T₁_identity {p : Tuple} (hp : p.Adm) (c : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    betaCauchy p c z = -(z-1)*betaCauchy (Move.T₁.step p) c z - Step.betaMoment (Move.T₁.step p) c := by
  have hq : 1 ≤ p.q := hp.2.2.2.2.1
  have hqN := Int.toNat_of_nonneg (show 0 ≤ p.q by omega)
  have hqN' := Int.toNat_of_nonneg (show 0 ≤ p.q-1 by omega)
  have he : p.q.toNat = (p.q-1).toNat+1 := by omega
  have hm : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Step.betaMonomial p c s = ((s : ℂ)-1)*(-Step.betaMonomial (Move.T₁.step p) c s) := by
    apply ae_of_all
    intro s
    simp only [Step.betaMonomial,Move.step,he,pow_succ]
    push_cast
    ring
  have hg : Integrable (fun s : ℝ => -Step.betaMonomial (Move.T₁.step p) c s)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    have hh := (Step.integrable_betaMonomial (Move.T₁.step p) c).neg
    change Integrable (fun s : ℝ => -Step.betaMonomial (Move.T₁.step p) c s) _ at hh
    exact hh
  have hs : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), |z.im| ≤ ‖(s : ℂ)-z‖ := by
    apply ae_of_all
    intro s
    simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] using Complex.abs_im_le_norm ((s : ℂ)-z)
  have hh := Step.cauchyAlong_affine Complex.continuous_ofReal.aestronglyMeasurable hg 1 hm (abs_pos.mpr hz) hs
  rw [cauchyAlong_neg,integral_neg] at hh
  change betaCauchy p c z = (z-1)*(-betaCauchy (Move.T₁.step p) c z) - Step.betaMoment (Move.T₁.step p) c at hh
  calc
    _ = _ := hh
    _ = _ := by ring

theorem tendsto_betaCauchy_T₁ {p : Tuple} (hp : p.Adm) (hm : (Move.T₁.step p).Adm) (c : ℕ) :
    Tendsto (betaCauchy p c) (𝓝 (1 : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0})
      (𝓝 (-Step.betaMoment (Move.T₁.step p) c)) := by
  have ht := (betaCauchy_pole_vanish hm c).neg.sub_const (Step.betaMoment (Move.T₁.step p) c)
  simp only [neg_zero,zero_sub] at ht
  apply ht.congr'
  change ∀ᶠ z : ℂ in (𝓝 (1 : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}),
    -((z-1)*betaCauchy (Move.T₁.step p) c z) - Step.betaMoment (Move.T₁.step p) c = betaCauchy p c z
  rw [eventually_inf_principal]
  apply Eventually.of_forall
  intro z hz
  rw [betaCauchy_T₁_identity hp c hz]
  ring

#print axioms betaCauchy_recurrence
#print axioms tendsto_betaCauchy_T₁
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel

