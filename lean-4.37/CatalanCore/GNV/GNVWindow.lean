module

public import CatalanCore.GNV.GNativeCharts
public import CatalanCore.GNV.GWitnessWindow
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace CatalanCore.GNV

open Polynomial CatalanCore.Uniform CatalanMeasure.Parametric

/-- The window theorem for the G family of any admissible design, from integral monic seed
models and a mod-`ℓ` witness for the product of their reductions. -/
theorem gWindow_of_witness (P : Parameters) (hP : Admissible P) {s : ℕ} (hs : 0 < s)
    (hdeg : ∀ i, (gSeeds P i).natDegree = P.n0 - P.g0)
    (m : Fin 3 → ℤ) (g : Fin 3 → ℤ[X]) (hm : ∀ i, m i ≠ 0)
    (hg : ∀ i, (g i).map (Int.castRingHom ℚ) =
      (gSeeds P i * C (gSeeds P i).leadingCoeff⁻¹).scaleRoots (m i : ℚ))
    (hmon : ∀ i, (g i).Monic)
    (ℓ : ℕ) [Fact ℓ.Prime] (stored : Fin 3 → (ZMod ℓ)[X])
    (hred : ∀ i, (g i).map (Int.castRingHom (ZMod ℓ)) = stored i)
    (hbez1 : ∃ a b : (ZMod ℓ)[X], a * ∏ i, stored i + b * (∏ i, stored i).derivative = 1)
    (hbez2 : ∃ c d : (ZMod ℓ)[X], c * ∏ i, stored i + d * (X ^ ℓ - X) = 1)
    {μ lo hi : ℝ} (hlo : 0 < lo) (hband : lo < hi) :
    NVWindow (gFamily P s) id μ lo hi := by
  obtain ⟨bound, hchart⟩ := g_nativeCharts P hP hs hdeg m g hm hg
  refine nvWindow_of_integral_seeds_witness (Pf := gFamily P s) id s hs (fun p => s * p)
    (Finset.range (bound + 1)) g hmon ?_ ?_ ?_ ℓ stored hred hbez1 hbez2 hlo hband
  · intro p prime _
    exact gFamily_adm P hs prime.out.pos
  · intro p _ _
    rfl
  · intro p prime hp x
    have hlarge : bound < p := by
      simp only [Finset.mem_range, not_lt] at hp
      omega
    exact @hchart p prime hlarge x
  
/-- The explicit witness hypotheses at the G239 witness prime `1429`: the reductions of the
integral seed models equal the stored polynomials (degree `211`), and their product is
squarefree (derivative Bézout identity) and root-free (Bézout identity against `X^1429 - X`). -/
def G239SeedWitness (g : Fin 3 → ℤ[X]) (stored : Fin 3 → (ZMod 1429)[X]) : Prop :=
  (∀ i, (g i).map (Int.castRingHom (ZMod 1429)) = stored i) ∧
  (∃ a b : (ZMod 1429)[X], a * ∏ i, stored i + b * (∏ i, stored i).derivative = 1) ∧
  (∃ c d : (ZMod 1429)[X], c * ∏ i, stored i + d * (X ^ 1429 - X) = 1)

instance : Fact (Nat.Prime 1429) := ⟨by norm_num⟩

/-- G239 = `S₄`, integer seed `(232,35,12,21,15)`, stride `4`, witness prime `1429`:
cofinal all-rational nonvanishing in every fixed positive relative window, from the
explicit seed degree hypothesis `hdeg` (degree `211`) and the named witness `G239SeedWitness`. -/
theorem g239_nvWindow
    (hdeg : ∀ i, (gSeeds g239 i).natDegree = 211)
    (m : Fin 3 → ℤ) (g : Fin 3 → ℤ[X]) (hm : ∀ i, m i ≠ 0)
    (hg : ∀ i, (g i).map (Int.castRingHom ℚ) =
      (gSeeds g239 i * C (gSeeds g239 i).leadingCoeff⁻¹).scaleRoots (m i : ℚ))
    (hmon : ∀ i, (g i).Monic)
    (stored : Fin 3 → (ZMod 1429)[X]) (W : G239SeedWitness g stored)
    {μ lo hi : ℝ} (hlo : 0 < lo) (hband : lo < hi) :
    NVWindow g239Family id μ lo hi :=
  gWindow_of_witness g239 g239_admissible (by norm_num : 0 < 4) (fun i => hdeg i) m g hm hg hmon
    1429 stored W.1 W.2.1 W.2.2 hlo hband

#print axioms gWindow_of_witness
#print axioms g239_nvWindow

end CatalanCore.GNV
