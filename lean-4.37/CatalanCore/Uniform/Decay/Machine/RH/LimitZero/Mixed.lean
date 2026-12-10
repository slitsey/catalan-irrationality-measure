module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.EndpointBounds
public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.InfinityBounds

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open Filter Topology Set Bornology

/-- Replace one component of the second row by the corresponding first component. -/
def mixedRow (f f' : Fin 4 → ℂ → ℂ) (k : Fin 4) : Fin 4 → ℂ → ℂ :=
  fun j => if j = k then f j else f' j

/-- The four normalized mixed products. -/
def normalizedMixed (e : Ends) (f f' : Fin 4 → ℂ → ℂ) (z : ℂ) : Fin 4 → ℂ :=
  fun k => normalizedProduct e (mixedRow f f' k) z

/-- Finitely many eventual component bounds bound the maximum norm. -/
theorem eventually_pi_norm_bounded {α : Type*} (L : Filter α) (P : α → Prop)
    (f : α → Fin 4 → ℂ)
    (hf : ∀ k, ∃ C : ℝ, ∀ᶠ z in L, P z → ‖f z k‖ ≤ C) :
    ∃ C : ℝ, ∀ᶠ z in L, P z → ‖f z‖ ≤ C := by
  choose C hC using hf
  let M := ∑ k, max (C k) 0
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  refine ⟨M, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hC] with z hz hzP
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  intro k
  exact (hz k hzP).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ k)))

/-- Both rows have the same allowed endpoint orders, hence so do all mixed rows. -/
theorem mixedRow_ends (e : Ends) (v : ℤ)
    (w w' : Fin 9 → Fin 4 → ℂ → ℂ) (f f' : Fin 4 → ℂ → ℂ)
    (hf : e.LimitRow v w f) (hf' : e.LimitRow v w' f') (k : Fin 4) :
    ∀ p ∈ e.endOrder, ∀ j, ∃ C : ℝ, ∀ᶠ z in 𝓝 (p.1 : ℂ), z.im ≠ 0 →
      ‖mixedRow f f' k j z‖ ≤ C * ‖z - p.1‖ ^ p.2 j := by
  intro p hp j
  by_cases hj : j = k
  · simpa only [mixedRow, if_pos hj] using hf.ends p hp j
  · simpa only [mixedRow, if_neg hj] using hf'.ends p hp j

/-- Both rows have the same allowed infinity orders, hence so do all mixed rows. -/
theorem mixedRow_infty (e : Ends) (v : ℤ)
    (w w' : Fin 9 → Fin 4 → ℂ → ℂ) (f f' : Fin 4 → ℂ → ℂ)
    (hf : e.LimitRow v w f) (hf' : e.LimitRow v w' f') (k : Fin 4) :
    ∀ j, ∃ C : ℝ, ∀ᶠ z in cobounded ℂ, z.im ≠ 0 →
      ‖mixedRow f f' k j z‖ ≤ C * ‖z‖ ^ ((![v - 1, 0, -1, -v - 1] : Fin 4 → ℤ) j) := by
  intro j
  by_cases hj : j = k
  · simpa only [mixedRow, if_pos hj] using hf.infty j
  · simpa only [mixedRow, if_neg hj] using hf'.infty j

/-- The norm of a mixed product is preserved by a sheet exchange with unit phases. -/
theorem mixed_product_jump_norm (s : Equiv.Perm (Fin 4))
    (a a' F G w u : Fin 4 → ℂ)
    (hF : ∀ j, F j = a (s j) * w j)
    (hG : ∀ j, G j = a' (s j) * (u j * w j))
    (hu : ∀ j, ‖u j‖ = 1) (hw : ‖∏ j, w j‖ = 1) (k : Fin 4) :
    ‖∏ j, if j = k then F j else G j‖ =
      ‖∏ j, if j = s k then a j else a' j‖ := by
  classical
  have heq : (∏ j, if j = k then F j else G j) =
      (∏ j, if j = k then a (s j) else a' (s j)) *
        (∏ j, if j = k then 1 else u j) * (∏ j, w j) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    split_ifs with hj <;> simp only [hF, hG] <;> ring
  have hunit : ‖∏ j, if j = k then (1 : ℂ) else u j‖ = 1 := by
    rw [norm_prod]
    simp only [apply_ite norm, norm_one, hu, ite_self, Finset.prod_const_one]
  rw [heq, norm_mul, norm_mul, hw, hunit, mul_one, mul_one]
  congr 1
  have hcond : (∏ j, if j = k then a (s j) else a' (s j)) =
      ∏ j, (fun i => if i = s k then a i else a' i) (s j) := by
    apply Finset.prod_congr rfl
    intro j _
    simp only [Equiv.apply_eq_iff_eq]
  rw [hcond]
  exact Equiv.prod_comp s (fun i => if i = s k then a i else a' i)

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero

