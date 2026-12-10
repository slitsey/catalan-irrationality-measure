module

public import Mathlib

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Set Metric MeasureTheory

def radialPoint (e z : ℂ) (t : ℝ) : ℂ := e+(t : ℂ)*(z-e)

theorem radialPoint_mem_ball {e z : ℂ} {r t : ℝ}
    (hz : z ∈ ball e r) (ht : t ∈ Icc (0 : ℝ) 1) : radialPoint e z t ∈ ball e r := by
  rw [mem_ball,dist_eq_norm] at hz ⊢
  calc
    ‖radialPoint e z t-e‖ = t*‖z-e‖ := by
      simp [radialPoint,norm_mul,Real.norm_of_nonneg ht.1]
    _ ≤ ‖z-e‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
    _ < r := hz

theorem radial_integral_eq {φ Y : ℂ → ℂ} {e r : ℝ} {z : ℂ}
    (hφ : ContinuousOn φ (ball (e : ℂ) r ∩ {w : ℂ | 0 ≤ w.im}))
    (hd : ∀ w ∈ ball (e : ℂ) r ∩ {w : ℂ | 0 < w.im}, HasDerivAt φ (Y w) w)
    (hz : z ∈ ball (e : ℂ) r) (him : 0 < z.im)
    (hint : IntervalIntegrable (fun t : ℝ => (z-e)*Y (radialPoint e z t)) volume 0 1) :
    ∫ t : ℝ in (0 : ℝ)..1, (z-e)*Y (radialPoint e z t) = φ z-φ e := by
  have hc : Continuous (radialPoint (e : ℂ) z) := by
    change Continuous (fun t : ℝ => (e : ℂ)+(t : ℂ)*(z-e))
    fun_prop
  have hmap : MapsTo (radialPoint (e : ℂ) z) (Icc (0 : ℝ) 1)
      (ball (e : ℂ) r ∩ {w : ℂ | 0 ≤ w.im}) := by
    intro t ht
    refine ⟨radialPoint_mem_ball hz ht,?_⟩
    change 0 ≤ (radialPoint e z t).im
    simpa [radialPoint] using mul_nonneg ht.1 him.le
  have hcont := hφ.comp hc.continuousOn hmap
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => φ (radialPoint e z s)) ((z-e)*Y (radialPoint e z t)) t := by
    have hi : 0 < (radialPoint e z t).im := by simpa [radialPoint] using mul_pos ht.1 him
    have hq : HasDerivAt (fun s : ℂ => (e : ℂ)+s*(z-e)) (z-e) (t : ℂ) := by
      convert ((hasDerivAt_id (t : ℂ)).mul_const (z-e)).const_add (e : ℂ) using 1 <;> try funext s
      all_goals try simp only [id_eq]
      all_goals ring
    have hh := ((hd _ ⟨radialPoint_mem_ball hz ⟨ht.1.le,ht.2.le⟩,hi⟩).comp (t : ℂ) hq).comp_ofReal
    convert hh using 1 <;> try funext s
    all_goals try dsimp [radialPoint]
    all_goals ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1) hcont hder hint
  simpa [radialPoint] using hFTC

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

