module

public import Mathlib.FieldTheory.Laurent
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

/-!
# Theorem D, layer 2a: rational-function substitution and dilation of expansions (row C06)

`subAlg k c` is the substitution `X ↦ k + c X` on `RatFunc K`; `coeA` expands a rational
function as a Laurent series; `dil c` is the dilation `x ↦ c x` of Laurent series (the fraction-field
extension of `PowerSeries.rescale`), with `coeA (subAlg 0 c g) = dil c (coeA g)`.  These carry the
boundary computation `β'(h) = p^i β(g)` of Theorem D.
-/

namespace CatalanCore.Uniform.Content.Generic.TheoremD
open Polynomial
variable {K : Type*} [Field K]

lemma ratfunc_ringHom_ext {A : Type*} [Field A] (f g : RatFunc K →+* A)
    (hC : ∀ k : K, f (RatFunc.C k) = g (RatFunc.C k)) (hX : f RatFunc.X = g RatFunc.X) : f = g := by
  have hp : ∀ q : K[X], f (algebraMap K[X] (RatFunc K) q) = g (algebraMap K[X] (RatFunc K) q) := by
    intro q
    have h : f.comp (algebraMap K[X] (RatFunc K)) = g.comp (algebraMap K[X] (RatFunc K)) := by
      apply Polynomial.ringHom_ext
      · intro k; simpa using hC k
      · simpa using hX
    exact DFunLike.congr_fun h q
  apply RingHom.ext
  intro x
  induction x using RatFunc.induction_on with
  | f p q hq => rw [map_div₀, map_div₀, hp, hp]

lemma ratfunc_algHom_ext {A : Type*} [Field A] [Algebra K A] (f g : RatFunc K →ₐ[K] A)
    (hX : f RatFunc.X = g RatFunc.X) : f = g := by
  have := ratfunc_ringHom_ext f.toRingHom g.toRingHom
    (fun k => by simp [← RatFunc.algebraMap_eq_C]) hX
  exact AlgHom.ext (fun x => DFunLike.congr_fun this x)

lemma comp_lin_injective (k c : K) (hc : c ≠ 0) :
    Function.Injective (Polynomial.aeval (R := K) (C k + C c * X : K[X])) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  rw [← Polynomial.comp_eq_aeval] at hf
  rcases Polynomial.comp_eq_zero_iff.1 hf with h | ⟨_, h⟩
  · exact h
  · exfalso
    have := congrArg (fun r : K[X] => r.coeff 1) h
    simp [hc] at this

noncomputable def subAlg (k c : K) (hc : c ≠ 0) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.mapAlgHom (Polynomial.aeval (R := K) (C k + C c * X : K[X]))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (comp_lin_injective k c hc))

lemma subAlg_algebraMap (k c : K) (hc : c ≠ 0) (q : K[X]) :
    subAlg k c hc (algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (Polynomial.aeval (R := K) (C k + C c * X : K[X]) q) := by
  have h := RatFunc.map_apply_div (Polynomial.aeval (R := K) (C k + C c * X : K[X]) : K[X] →ₐ[K] K[X])
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (comp_lin_injective k c hc)) q 1
  simpa [subAlg, RatFunc.coe_mapAlgHom_eq_coe_map] using h

lemma subAlg_X (k c : K) (hc : c ≠ 0) :
    subAlg k c hc RatFunc.X = RatFunc.C k + RatFunc.C c * RatFunc.X := by
  rw [← RatFunc.algebraMap_X, subAlg_algebraMap]
  simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]

lemma subAlg_C (k c : K) (hc : c ≠ 0) (a : K) : subAlg k c hc (RatFunc.C a) = RatFunc.C a := by
  rw [← RatFunc.algebraMap_C, subAlg_algebraMap]; simp


lemma sub_laurent (k c : K) (hc : c ≠ 0) (g : RatFunc K) :
    subAlg k c hc (RatFunc.laurent (-1) g) = subAlg (k - 1) c hc g := by
  have : (subAlg k c hc).comp (RatFunc.laurent (-1)) = subAlg (k - 1) c hc := by
    apply ratfunc_algHom_ext
    simp [subAlg_X, subAlg_C]
    ring
  exact DFunLike.congr_fun this g

lemma sub_laurent' (c : K) (hc : c ≠ 0) (g : RatFunc K) :
    subAlg 0 c hc (RatFunc.laurent (-1) g) = RatFunc.laurent (-1) (subAlg (c - 1) c hc g) := by
  have : (subAlg 0 c hc).comp (RatFunc.laurent (-1)) =
      (RatFunc.laurent (-1)).comp (subAlg (c - 1) c hc) := by
    apply ratfunc_algHom_ext
    simp [subAlg_X, subAlg_C]
    ring
  exact DFunLike.congr_fun this g

open scoped LaurentSeries RatFunc

lemma rescale_injective (c : K) (hc : c ≠ 0) : Function.Injective (PowerSeries.rescale c) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext n
  have := congrArg (PowerSeries.coeff n) hf
  simpa [PowerSeries.coeff_rescale, hc] using this

noncomputable def dil (c : K) (hc : c ≠ 0) : LaurentSeries K →+* LaurentSeries K :=
  IsFractionRing.lift (A := PowerSeries K) (K := LaurentSeries K)
    (g := (algebraMap (PowerSeries K) (LaurentSeries K)).comp (PowerSeries.rescale c))
    ((IsFractionRing.injective (PowerSeries K) (LaurentSeries K)).comp (rescale_injective c hc))

lemma dil_coe (c : K) (hc : c ≠ 0) (φ : PowerSeries K) :
    dil c hc (φ : LaurentSeries K) = ((PowerSeries.rescale c φ : PowerSeries K) : LaurentSeries K) := by
  have h1 : (φ : LaurentSeries K) = algebraMap (PowerSeries K) (LaurentSeries K) φ := by
    rw [LaurentSeries.coe_algebraMap]
  rw [h1]
  have := IsFractionRing.lift_algebraMap (A := PowerSeries K) (K := LaurentSeries K)
    (g := (algebraMap (PowerSeries K) (LaurentSeries K)).comp (PowerSeries.rescale c))
    ((IsFractionRing.injective (PowerSeries K) (LaurentSeries K)).comp (rescale_injective c hc)) φ
  simp only [dil]
  rw [this]
  simp [LaurentSeries.coe_algebraMap]

noncomputable def coeA : RatFunc K →+* LaurentSeries K := algebraMap (RatFunc K) (LaurentSeries K)

lemma coeA_poly (P : K[X]) : coeA (algebraMap K[X] (RatFunc K) P) = ((P : PowerSeries K) : LaurentSeries K) := by
  have := RatFunc.coe_coe P
  rw [this]; rfl

lemma coeA_sub0 (c : K) (hc : c ≠ 0) (g : RatFunc K) :
    coeA (subAlg 0 c hc g) = dil c hc (coeA g) := by
  have : (coeA (K := K)).comp (subAlg 0 c hc).toRingHom = (dil c hc).comp coeA := by
    apply ratfunc_ringHom_ext
    · intro k
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [subAlg_C, ← RatFunc.algebraMap_C, coeA_poly, dil_coe]
      have hr : PowerSeries.rescale c (PowerSeries.C k) = PowerSeries.C k := by
        ext n; by_cases hn : n = 0 <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C, hn]
      simp [Polynomial.coe_C, hr]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, subAlg_X, map_add, map_mul]
      rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, coeA_poly, coeA_poly, coeA_poly, dil_coe]
      simp
  exact DFunLike.congr_fun this g

end CatalanCore.Uniform.Content.Generic.TheoremD
