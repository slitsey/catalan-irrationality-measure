module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.MovingGauges
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.PlacedBounds

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

theorem place_sub (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) (A B C D : Mat2) :
    place e A B-place e C D = place e (A-C) (B-D) :=
  ((placeLinear e).map_sub (A,B) (C,D)).symm

theorem uniform_moving_right_gauge_on {ι α β R : Type*} [NormedRing R] {l : Filter ι}
    {K : Set α} {F : ι → α → R} {f : α → R} {D : ι → β → α → R} {B : ℝ}
    {V : ι → β → Prop} (hF : TendstoUniformlyOn F f l K) (hB : 0 ≤ B)
    (hD : ∀ j p, V j p → ∀ z ∈ K, ‖D j p z‖ ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, ∀ p, V j p → ∀ z ∈ K, ‖F j z*D j p z-f z*D j p z‖ ≤ ε := by
  classical
  let D' (j : ι) (p : β) (z : α) := if V j p then D j p z else 0
  have hD' : ∀ j p z, z ∈ K → ‖D' j p z‖ ≤ B := by
    intro j p z hz
    by_cases hp : V j p
    · simpa only [D',hp,ite_true] using hD j p hp z hz
    · simpa only [D',hp,ite_false,norm_zero] using hB
  filter_upwards [uniform_moving_right_gauge hF hB hD' hε] with j hj p hp z hz
  simpa only [D',hp,ite_true] using hj p z hz

theorem uniform_moving_placed {ι α β : Type*} {l : Filter ι} {K : Set α}
    {F : ι → α → Mat2} {f : α → Mat2} {D V : ι → β → α → Mat2}
    {Valid : ι → β → Prop} {B : ℝ} (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2))
    (hF : TendstoUniformlyOn F f l K) (hB : 0 ≤ B)
    (hD : ∀ j p, Valid j p → ∀ z ∈ K, ‖D j p z‖ ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, ∀ p, Valid j p → ∀ z ∈ K,
      ‖place e (F j z*D j p z) (V j p z)-place e (f z*D j p z) (V j p z)‖ ≤ ε := by
  filter_upwards [uniform_moving_right_gauge_on hF hB hD (div_pos hε (by norm_num : (0 : ℝ) < 4))]
    with j hj p hp z hz
  calc
    _ = ‖place e (F j z*D j p z-f z*D j p z) 0‖ := by rw [place_sub,sub_self]
    _ ≤ placeNorm e*(‖F j z*D j p z-f z*D j p z‖+‖(0 : Mat2)‖) := place_norm_bound e _ _
    _ = 4*‖F j z*D j p z-f z*D j p z‖ := by rw [placeNorm,norm_zero,add_zero]
    _ ≤ 4*(ε/4) := mul_le_mul_of_nonneg_left (hj p hp z hz) (by norm_num)
    _ = ε := by ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
