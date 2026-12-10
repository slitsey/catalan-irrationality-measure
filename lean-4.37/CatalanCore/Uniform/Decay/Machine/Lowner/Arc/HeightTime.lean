module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.ClockLift
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Set Complex Filter Topology

noncomputable def heightRoot (T t : ℝ) : ℝ :=
  ((Set.projIcc 0 1 (by norm_num) ((T-t)/T) : Icc (0:ℝ) 1) : ℝ) ^ (1/3:ℝ)

 theorem heightRoot_continuous (T : ℝ) : Continuous (heightRoot T) := by
  unfold heightRoot
  exact (Real.continuous_rpow_const (q := (1/3:ℝ)) (by norm_num)).comp
    (continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop)))

 theorem heightRoot_mem (T t : ℝ) : heightRoot T t ∈ Icc (0:ℝ) 1 := by
  let q := Set.projIcc 0 1 (by norm_num) ((T-t)/T)
  exact ⟨Real.rpow_nonneg q.property.1 _,Real.rpow_le_one q.property.1 q.property.2 (by norm_num)⟩

 theorem heightRoot_eq {T t : ℝ} (hT : 0<T) (ht : t ∈ Icc (0:ℝ) T) :
    heightRoot T t = ((T-t)/T)^(1/3:ℝ) := by
  have hq : (T-t)/T ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr ht.2) hT.le
    · exact (div_le_one hT).mpr (by linarith [ht.1])
  unfold heightRoot
  rw [Set.projIcc_of_mem _ hq]

 theorem heightRoot_interior {T t : ℝ} (hT : 0<T) (ht : t ∈ Ioo (0:ℝ) T) :
    heightRoot T t ∈ Ioo (0:ℝ) 1 := by
  rw [heightRoot_eq hT (Ioo_subset_Icc_self ht)]
  have hp : 0<(T-t)/T := div_pos (sub_pos.mpr ht.2) hT
  exact ⟨Real.rpow_pos_of_pos hp _,Real.rpow_lt_one hp.le
    ((div_lt_one hT).mpr (by linarith [ht.1])) (by norm_num)⟩

 theorem heightRoot_cube {T t : ℝ} (hT : 0<T) (ht : t ∈ Icc (0:ℝ) T) :
    T*(heightRoot T t)^3=T-t := by
  rw [heightRoot_eq hT ht]
  have hq : 0≤(T-t)/T := div_nonneg (sub_nonneg.mpr ht.2) hT.le
  have hc : (((T-t)/T)^(1/3:ℝ))^3=(T-t)/T := by
    simpa using Real.rpow_inv_natCast_pow (n := 3) hq (by norm_num)
  rw [hc,mul_div_cancel₀ _ hT.ne']

 theorem heightRoot_zero {T : ℝ} (hT : 0<T) : heightRoot T 0=1 := by
  rw [heightRoot_eq hT ⟨le_rfl,hT.le⟩]
  simp [hT.ne']
 theorem heightRoot_end {T : ℝ} (hT : 0<T) : heightRoot T T=0 := by
  rw [heightRoot_eq hT ⟨hT.le,le_rfl⟩]
  norm_num

#print axioms heightRoot_cube
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc

