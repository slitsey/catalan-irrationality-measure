module

public import Mathlib
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Polynomial Finset

theorem root_norm_lt_sum_bound {p : ℂ[X]} (hp : p ≠ 0) {w : ℂ} (hw : p.IsRoot w) :
    ‖w‖ < (∑ i ∈ range p.natDegree, ‖p.coeff i‖) / ‖p.leadingCoeff‖ + 1 := by
  have hs : (range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤
      ∑ i ∈ range p.natDegree, ‖p.coeff i‖₊ := by
    apply Finset.sup_le
    intro i hi
    exact Finset.single_le_sum (fun j hj => (show (0 : NNReal) ≤ ‖p.coeff j‖₊ from zero_le)) hi
  have hh := hw.norm_lt_cauchyBound hp
  have hb : p.cauchyBound ≤ (∑ i ∈ range p.natDegree, ‖p.coeff i‖₊) / ‖p.leadingCoeff‖₊ + 1 := by
    unfold Polynomial.cauchyBound
    exact add_le_add (div_le_div_of_nonneg_right hs (show (0 : NNReal) ≤ ‖p.leadingCoeff‖₊ from zero_le)) le_rfl
  have hhR := NNReal.coe_lt_coe.mpr (hh.trans_le hb)
  simpa only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_sum, NNReal.coe_one, coe_nnnorm] using hhR

theorem polynomial_roots_locally_bounded {F : ℂ → ℂ[X]} {a : ℂ} {n : ℕ}
    (hcoeff : ∀ i < n + 1, ContinuousAt (fun z => (F z).coeff i) a)
    (hlead : (F a).coeff n ≠ 0)
    (hdeg : ∀ᶠ z in 𝓝 a, (F z).natDegree = n) :
    ∃ A > (0 : ℝ), ∀ᶠ z in 𝓝 a, ∀ w : ℂ, (F z).IsRoot w → ‖w‖ ≤ A := by
  let B : ℂ → ℝ := fun z => (∑ i ∈ range n, ‖(F z).coeff i‖) / ‖(F z).coeff n‖ + 1
  have hsum : ContinuousAt (fun z => ∑ i ∈ range n, ‖(F z).coeff i‖) a := by
    have hall (S : Finset ℕ) (hS : ∀ i ∈ S, i < n + 1) :
        ContinuousAt (fun z => ∑ i ∈ S, ‖(F z).coeff i‖) a := by
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℝ)) a)
      | @insert i S hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((hcoeff i (hS i (Finset.mem_insert_self i S))).norm).fun_add
          (ih (fun j hj => hS j (Finset.mem_insert_of_mem hj)))
    exact hall (range n) (fun i hi => by have hh := mem_range.mp hi; omega)
  have hB : ContinuousAt B a := (hsum.div (hcoeff n (by omega)).norm (norm_ne_zero_iff.mpr hlead)).add continuousAt_const
  have hBp : 0 ≤ B a := by dsimp [B]; positivity
  have hnear : ∀ᶠ z in 𝓝 a, B z < B a + 1 := hB.eventually (Iio_mem_nhds (by linarith))
  have hn : ∀ᶠ z in 𝓝 a, (F z).coeff n ≠ 0 := (hcoeff n (by omega)).eventually (isOpen_ne.mem_nhds hlead)
  refine ⟨B a + 1, by linarith, ?_⟩
  filter_upwards [hnear, hn, hdeg] with z hz hzn hzd w hw
  have hF : F z ≠ 0 := by intro he; simp [he] at hzn
  have hb := root_norm_lt_sum_bound hF hw
  rw [hzd, ← Polynomial.coeff_natDegree, hzd] at hb
  exact hb.le.trans (by exact hz.le)

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
