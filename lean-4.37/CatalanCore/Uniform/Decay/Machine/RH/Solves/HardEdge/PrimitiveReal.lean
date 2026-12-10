module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Phase

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

open Complex Filter Topology MeasureTheory Set
open SimpleEnd (segmentPoint)

theorem primitiveCoefficient_div_const (b : ℂ → ℂ) (e z c : ℂ) :
    primitiveCoefficient (fun w => b w / c) e z = primitiveCoefficient b e z / c := by
  unfold primitiveCoefficient kernel
  rw [← integral_div]
  congr 1
  funext t
  ring

theorem primitiveCoefficient_real {b : ℂ → ℂ} {e z : ℂ}
    (hreal : ∀ t ∈ Icc (0 : ℝ) 1, star (b (segmentPoint e z t)) = b (segmentPoint e z t)) :
    star (primitiveCoefficient b e z) = primitiveCoefficient b e z := by
  unfold primitiveCoefficient
  simp only [Complex.star_def]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hh := hreal t (Ioc_subset_Icc_self ht)
  simp only [Complex.star_def] at hh
  have h4 : (starRingEnd ℂ) (4 : ℂ) = 4 := by simpa using Complex.conj_ofReal (4 : ℝ)
  simp [kernel, hh, h4]

theorem primitiveCoefficient_normalized_real {b : ℂ → ℂ} {e z : ℂ} (hb0 : b e ≠ 0)
    (hreal : ∀ t ∈ Icc (0 : ℝ) 1,
      star (b (segmentPoint e z t) / b e) = b (segmentPoint e z t) / b e) :
    star (primitiveCoefficient b e z / primitiveCoefficient b e e) =
      primitiveCoefficient b e z / primitiveCoefficient b e e := by
  have hh := primitiveCoefficient_real (b := fun w => b w / b e) hreal
  have he : primitiveCoefficient b e z / primitiveCoefficient b e e =
      (1 / 4 : ℂ) * primitiveCoefficient (fun w => b w / b e) e z := by
    rw [primitiveCoefficient_center, primitiveCoefficient_div_const]
    field_simp
    <;> ring
  rw [he]
  simp [map_mul, hh]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

