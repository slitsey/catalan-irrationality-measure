module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealParameter
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealLegRestriction
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex

 theorem cubicClock_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    3*t^2-2*t^3 ∈ Icc (0 : ℝ) 1 := by
  have h0 := cubicClock_strictMono.monotoneOn (show (0 : ℝ) ∈ Icc 0 1 by norm_num) ht ht.1
  have h1 := cubicClock_strictMono.monotoneOn ht (show (1 : ℝ) ∈ Icc 0 1 by norm_num) ht.2
  constructor <;> norm_num at h0 h1 ⊢ <;> assumption

 theorem cubicClock_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    3*t^2-2*t^3 ∈ Ioo (0 : ℝ) 1 := by
  have h0 := cubicClock_strictMono (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (Ioo_subset_Icc_self ht) ht.1
  have h1 := cubicClock_strictMono (Ioo_subset_Icc_self ht) (show (1 : ℝ) ∈ Icc 0 1 by norm_num) ht.2
  constructor <;> norm_num at h0 h1 ⊢ <;> assumption

 theorem realSmoothLeg_range (a b : ℝ) (hab : a < b) :
    (realSmoothLeg a b hab).range = Complex.ofReal '' Icc a b := by
  let φ : ℝ → ℝ := fun t => a+(b-a)*(3*t^2-2*t^3)
  have hm : MapsTo φ (Icc (0 : ℝ) 1) (Icc a b) := by
    intro t ht
    have hh := cubicClock_mem_Icc ht
    constructor <;> dsimp [φ] <;> nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) hh.1,
      mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hh.2)]
  have hc : Icc a b ⊆ φ '' Icc (0 : ℝ) 1 := by
    have hh := intermediate_value_Icc zero_le_one (show ContinuousOn φ (Icc 0 1) by dsimp [φ]; fun_prop)
    have h0 : φ 0 = a := by dsimp [φ]; ring
    have h1 : φ 1 = b := by dsimp [φ]; ring
    simpa only [h0,h1] using hh
  ext z
  constructor
  · rintro ⟨t,ht,he⟩
    refine ⟨φ t,hm ht,?_⟩
    change realParameter a b (t : ℂ) = z at he
    rw [←he]
    exact (realParameter_ofReal a b t).symm
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨t,ht,he⟩ := hc hr
    refine ⟨t,ht,?_⟩
    change realParameter a b (t : ℂ) = (r : ℂ)
    rw [realParameter_ofReal]
    exact_mod_cast he

 theorem realSmoothLeg_range_real (a b : ℝ) (hab : a < b) {z : ℂ}
    (hz : z ∈ (realSmoothLeg a b hab).range) : z.im = 0 ∧ z.re ∈ Icc a b := by
  rw [realSmoothLeg_range] at hz
  obtain ⟨r,hr,rfl⟩ := hz
  exact ⟨ofReal_im _,hr⟩

 theorem realSmoothLeg_arc_real (a b : ℝ) (hab : a < b) {z : ℂ}
    (hz : z ∈ (realSmoothLeg a b hab).arc) : z.im = 0 ∧ z.re ∈ Ioo a b := by
  obtain ⟨t,ht,he⟩ := hz
  change realParameter a b (t : ℂ) = z at he
  rw [←he,realParameter_ofReal]
  simp only [ofReal_im,ofReal_re,true_and]
  have hh := cubicClock_mem_Ioo ht
  constructor <;> nlinarith [mul_pos (sub_pos.mpr hab) hh.1,
    mul_pos (sub_pos.mpr hab) (sub_pos.mpr hh.2)]

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.realSmoothLeg_range
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.realSmoothLeg_arc_real
