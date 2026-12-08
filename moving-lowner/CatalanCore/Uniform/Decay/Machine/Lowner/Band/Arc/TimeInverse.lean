module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Clock
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Homeomorph.Lemmas
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Set Filter Topology

 theorem clock_continuous (b : Bool) (T : ℝ) : Continuous (clock b T) :=
  continuous_iff_continuousAt.mpr (fun σ => (clock_hasDerivAt b T σ).continuousAt)
 theorem clock_mem_Icc (b : Bool) {T σ : ℝ} (hT : 0<T) (hσ : σ ∈ Icc (0:ℝ) 1) :
    clock b T σ ∈ Icc (0:ℝ) T := by
  have hl := (clock_strictMono b hT).monotoneOn (show (0:ℝ) ∈ Icc 0 1 by norm_num) hσ hσ.1
  have hr := (clock_strictMono b hT).monotoneOn hσ (show (1:ℝ) ∈ Icc 0 1 by norm_num) hσ.2
  constructor
  · simpa only [clock_zero] using hl
  · simpa only [clock_one] using hr

noncomputable def clockMap (b : Bool) {T : ℝ} (hT : 0<T) : Icc (0:ℝ) 1 → Icc (0:ℝ) T :=
  fun σ => ⟨clock b T σ.val,clock_mem_Icc b hT σ.property⟩
 theorem clockMap_continuous (b : Bool) {T : ℝ} (hT : 0<T) : Continuous (clockMap b hT) :=
  Continuous.subtype_mk ((clock_continuous b T).comp continuous_subtype_val) _
 theorem clockMap_injective (b : Bool) {T : ℝ} (hT : 0<T) : Function.Injective (clockMap b hT) := by
  intro σ τ he
  apply Subtype.ext
  exact (clock_strictMono b hT).injOn σ.property τ.property (congrArg Subtype.val he)
 theorem clockMap_surjective (b : Bool) {T : ℝ} (hT : 0<T) : Function.Surjective (clockMap b hT) := by
  intro t
  have ht : t.val ∈ Icc (clock b T 0) (clock b T 1) := by simpa only [clock_zero,clock_one] using t.property
  obtain ⟨σ,hσ,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) (clock_continuous b T).continuousOn ht
  exact ⟨⟨σ,hσ⟩,Subtype.ext he⟩

noncomputable def clockHomeomorph (b : Bool) {T : ℝ} (hT : 0<T) : Icc (0:ℝ) 1 ≃ₜ Icc (0:ℝ) T :=
  ((clockMap_continuous b hT).isClosedEmbedding (clockMap_injective b hT)).isEmbedding.toHomeomorphOfSurjective
    (clockMap_surjective b hT)
 theorem clockHomeomorph_apply (b : Bool) {T : ℝ} (hT : 0<T) (σ : Icc (0:ℝ) 1) :
    ((clockHomeomorph b hT) σ).val=clock b T σ.val := rfl

noncomputable def parameter (b : Bool) {T : ℝ} (hT : 0<T) (t : ℝ) : ℝ :=
  ((clockHomeomorph b hT).symm (Set.projIcc 0 T hT.le t)).val
 theorem parameter_mem (b : Bool) {T : ℝ} (hT : 0<T) (t : ℝ) : parameter b hT t ∈ Icc (0:ℝ) 1 :=
  ((clockHomeomorph b hT).symm (Set.projIcc 0 T hT.le t)).property
 theorem parameter_continuous (b : Bool) {T : ℝ} (hT : 0<T) : Continuous (parameter b hT) :=
  continuous_subtype_val.comp ((clockHomeomorph b hT).symm.continuous.comp continuous_projIcc)
 theorem clock_parameter (b : Bool) {T t : ℝ} (hT : 0<T) (ht : t ∈ Icc (0:ℝ) T) :
    clock b T (parameter b hT t)=t := by
  have he := congrArg Subtype.val ((clockHomeomorph b hT).apply_symm_apply (Set.projIcc 0 T hT.le t))
  rw [clockHomeomorph_apply,Set.projIcc_of_mem _ ht] at he
  simpa only [parameter,Set.projIcc_of_mem _ ht] using he
 theorem parameter_clock (b : Bool) {T σ : ℝ} (hT : 0<T) (hσ : σ ∈ Icc (0:ℝ) 1) :
    parameter b hT (clock b T σ)=σ :=
  (clock_strictMono b hT).injOn (parameter_mem b hT _) hσ
    (clock_parameter b hT (clock_mem_Icc b hT hσ))
 theorem parameter_zero (b : Bool) {T : ℝ} (hT : 0<T) : parameter b hT 0=0 := by
  simpa only [clock_zero] using parameter_clock b hT (show (0:ℝ) ∈ Icc 0 1 by norm_num)
 theorem parameter_end (b : Bool) {T : ℝ} (hT : 0<T) : parameter b hT T=1 := by
  simpa only [clock_one] using parameter_clock b hT (show (1:ℝ) ∈ Icc 0 1 by norm_num)

 theorem parameter_interior (b : Bool) {T t : ℝ} (hT : 0<T) (ht : t ∈ Ioo (0:ℝ) T) :
    parameter b hT t ∈ Ioo (0:ℝ) 1 := by
  have hm := parameter_mem b hT t
  have he := clock_parameter b hT (Ioo_subset_Icc_self ht)
  constructor
  · by_contra hh
    have hz : parameter b hT t=0 := le_antisymm (le_of_not_gt hh) hm.1
    rw [hz,clock_zero] at he
    linarith [ht.1]
  · by_contra hh
    have hz : parameter b hT t=1 := le_antisymm hm.2 (le_of_not_gt hh)
    rw [hz,clock_one] at he
    linarith [ht.2]
#print axioms clock_parameter
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc


