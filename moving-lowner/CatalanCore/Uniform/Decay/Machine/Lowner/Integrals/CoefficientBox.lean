module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.ChosenScale

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
open Complex Set Filter Topology
open scoped BigOperators

def coordinateAbs {n : ℕ} (lo hi : Fin n→ℚ) (i : Fin n) : ℚ := max |lo i| |hi i|
def boxL1 (L : Layout) (b : Block) (lo hi : Fin L.parameterCount→ℚ) : ℚ :=
  ∑k : Fin (L.count b),(coordinateAbs lo hi (L.index b k false)+coordinateAbs lo hi (L.index b k true))
def chosenBoxCheck (L : Layout) (lo hi : Fin L.parameterCount→ℚ) (a d K : ℚ) : Bool :=
  amplitudeCheck a d (boxL1 L .numerator lo hi) K

 theorem coordinateAbs_bound {n : ℕ} (lo hi : Fin n→ℚ) (x : Fin n→ℝ)
    (hx : ∀i,(lo i : ℝ)≤x i ∧ x i≤(hi i : ℝ)) (i : Fin n) : |x i|≤(coordinateAbs lo hi i : ℝ) := by
  have hl : |(lo i : ℝ)|≤(coordinateAbs lo hi i : ℝ) := by exact_mod_cast le_max_left |lo i| |hi i|
  have hh : |(hi i : ℝ)|≤(coordinateAbs lo hi i : ℝ) := by exact_mod_cast le_max_right |lo i| |hi i|
  apply abs_le.mpr
  exact ⟨(neg_le_neg hl).trans ((neg_abs_le (lo i : ℝ)).trans (hx i).1),
    (hx i).2.trans ((le_abs_self (hi i : ℝ)).trans hh)⟩

 theorem boxL1_bound (L : Layout) (b : Block) (lo hi : Fin L.parameterCount→ℚ) (x : Fin L.parameterCount→ℝ)
    (hx : ∀i,(lo i : ℝ)≤x i ∧ x i≤(hi i : ℝ)) {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) :
    ‖blockValue L b x t‖≤(boxL1 L b lo hi : ℝ) := by
  unfold blockValue
  rw [←List.ofFn_eq_map,List.sum_ofFn]
  calc
    _ ≤ ∑k : Fin (L.count b),‖coefficient (L.index b) x k*(t : ℂ)^k.val‖ := norm_sum_le _ _
    _ ≤ ∑k : Fin (L.count b),((coordinateAbs lo hi (L.index b k false) : ℝ)+
        (coordinateAbs lo hi (L.index b k true) : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hp : ‖(t : ℂ)^k.val‖≤1 := by
        rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
        exact pow_le_one₀ ht.1 ht.2
      have hc : ‖coefficient (L.index b) x k‖≤(coordinateAbs lo hi (L.index b k false) : ℝ)+
          (coordinateAbs lo hi (L.index b k true) : ℝ) := by
        calc
          _ ≤ |x (L.index b k false)|+|x (L.index b k true)| := by
            simpa [coefficient] using Complex.norm_le_abs_re_add_abs_im (coefficient (L.index b) x k)
          _ ≤ _ := add_le_add (coordinateAbs_bound lo hi x hx _) (coordinateAbs_bound lo hi x hx _)
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans (by simpa only [mul_one] using hc)
    _ = _ := by unfold boxL1; push_cast; rfl

 theorem Regular.bounded_chosenBox {L : Layout} {M : ℚ×ℚ} {x : Fin L.parameterCount→ℝ} {y : ℝ→ℂ}
    (h : Regular L M x y) (lo hi : Fin L.parameterCount→ℚ) (a d K : ℚ)
    (hc : chosenBoxCheck L lo hi a d K=true)
    (hx : ∀i,(lo i : ℝ)≤x i ∧ x i≤(hi i : ℝ))
    (hR : ∀t∈Icc (0 : ℝ) 1,4*(a : ℝ)^2≤‖blockValue L .radicand x t‖)
    (hD : ∀t∈Icc (0 : ℝ) 1,2*(d : ℝ)≤‖blockValue L .denominator x t‖) :
    (descriptor L M K).Bounded x y ∧ (descriptor L M K).BoundedNear x := by
  have hcheck : amplitudeCheck a d (boxL1 L .numerator lo hi) K=true := hc
  obtain ⟨ha,hd,hK,hb,hamp⟩ := amplitudeCheck_sound _ _ _ _ hcheck
  have hB : ∀t∈Icc (0 : ℝ) 1,‖blockValue L .numerator x t‖≤(boxL1 L .numerator lo hi : ℝ) :=
    fun t ht=>boxL1_bound L .numerator lo hi x hx ht
  constructor
  · apply h.bounded_of_scale_bounds K a d (boxL1 L .numerator lo hi) hK ha hd
    · intro t ht
      have hh := hR t ht
      nlinarith [sq_nonneg (a : ℝ)]
    · intro t ht
      have hh := hD t ht
      have hp : 0<(d : ℝ) := by exact_mod_cast hd
      linarith
    · exact hB
    · linarith
  · exact h.boundedNear_chosenScale K a d (boxL1 L .numerator lo hi) hcheck hR hD hB

#print axioms Regular.bounded_chosenBox
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
