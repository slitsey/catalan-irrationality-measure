module

public import CatalanCore.Uniform.Content.Generic.HOL.Correct
public import CatalanCore.Uniform.Content.Generic.HOL.Dict
public import CatalanCore.Uniform.Content.Generic.UR.FamilyForm

@[expose] public section

/-!
# The orientation link (spec §1.2, ledger entry C07): `t = k`

The Gamma run of D(2), `Γ(k + b + L)/Γ(k + b) = runTerm b L k = ∏_{m<L} (k + b + m)` (`HOL/Dict`), is the
evaluation at `t = k` of the weight `R(t) = ∏ (t − a)^{ord a}` of the compiled family's `Conf`
(`Conf.ofFamily`, poles at `a = −j`, `j/n` in the support).  Precisely: for a split description `S`
(`SplitScheme`), `wtRF K (Conf.ofFamily S.family n).pts (Conf.ofFamily S.family n).ord` is the product of
the run polynomials `∏_{j ∈ (nb₀, na₀]} (X + j)^{±mult}` of its factors, and `runTerm_eq_eval` identifies
each run polynomial at `X = k` with `runTerm`.  So the summation variable of the construction is `t = k`
(roots at `t = −j`), consistent with the Python compile.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial CatalanCore.Uniform.Content.Generic.UR

noncomputable section

variable {K : Type*} [Field K]

/-- The run polynomial `∏_{j ∈ (B, A]} (X + j)` (the zero run of `Γ(X + A + 1)/Γ(X + B + 1)`). -/
def runPoly (K : Type*) [Field K] (B A : ℤ) : K[X] := ∏ j ∈ Finset.Ioc B A, (X + C (j : K))

/-- The embedding `m ↦ B + 1 + m`. -/
def shiftEmb (B : ℤ) : ℕ ↪ ℤ := ⟨fun m : ℕ => B + 1 + (m : ℤ), fun m m' h => by simpa using h⟩

@[simp] theorem shiftEmb_apply (B : ℤ) (m : ℕ) : shiftEmb B m = B + 1 + (m : ℤ) := rfl

theorem Ioc_eq_map_range (B A : ℤ) :
    Finset.Ioc B A = (Finset.range (A - B).toNat).map (shiftEmb B) := by
  ext j
  simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_range, shiftEmb_apply]
  constructor
  · intro h
    exact ⟨(j - B - 1).toNat, by omega, by omega⟩
  · rintro ⟨m, hm, rfl⟩
    omega

/-- **`runTerm` is the run polynomial at `X = k`.** -/
theorem runTerm_eq_eval (B A : ℤ) (k : ℕ) :
    runTerm ((B : K) + 1) (A - B).toNat k = (runPoly K B A).eval (k : K) := by
  unfold runTerm runPoly
  rw [Ioc_eq_map_range, Finset.prod_map, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp only [shiftEmb_apply, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  push_cast
  ring

/-- The weight factor of a Gamma factor `[Γ(k + a₀ n + 1)/Γ(k + b₀ n + 1)]^mult` as a rational function
in `t`: `(∏_{j ∈ (nb₀, na₀]} (t + j))^{mult}` (zero run) or its inverse (pole run). -/
def GammaFactor.rf (K : Type*) [Field K] (n : ℕ) (f : GammaFactor) : RatFunc K :=
  if f.b0 < f.a0 then (algebraMap K[X] (RatFunc K) (runPoly K ⌊(n : ℚ) * f.b0⌋ ⌊(n : ℚ) * f.a0⌋)) ^ f.mult
  else ((algebraMap K[X] (RatFunc K) (runPoly K ⌊(n : ℚ) * f.a0⌋ ⌊(n : ℚ) * f.b0⌋)) ^ f.mult)⁻¹

theorem mem_Ioc_floor_iff {n : ℕ} (hn : 0 < n) (lo hi : ℚ) (j : ℤ) :
    j ∈ Finset.Ioc ⌊(n : ℚ) * lo⌋ ⌊(n : ℚ) * hi⌋ ↔ lo < (j : ℚ) / n ∧ (j : ℚ) / n ≤ hi := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  rw [Finset.mem_Ioc, lt_div_iff₀ hn', div_le_iff₀ hn', Int.floor_lt, Int.le_floor]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- `∏` over the points of the `p`-th power with the signed order of one factor: the factor's run. -/
theorem prod_pts_signed (S : SplitScheme) {n : ℕ} (hn : 0 < n) (f : GammaFactor) (hf : f ∈ S.factors)
    (hm : 0 < f.mult) (hne : f.a0 ≠ f.b0) :
    ∏ j ∈ (Conf.ofFamilyPos S.family n).pts,
      (algebraMap K[X] (RatFunc K) (X + C ((j : ℤ) : K))) ^ (f.signedOrder ((j : ℚ) / n)) =
      GammaFactor.rf K n f := by
  have hx : ∀ j : ℤ, algebraMap K[X] (RatFunc K) (X + C ((j : ℤ) : K)) ≠ 0 := fun j =>
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 (Polynomial.X_add_C_ne_zero _)
  unfold GammaFactor.rf GammaFactor.signedOrder
  have hsub : ∀ lo hi : ℚ, (∃ s ∈ S.family.segments, s.lo = lo ∧ s.hi = hi) →
      Finset.Ioc ⌊(n : ℚ) * lo⌋ ⌊(n : ℚ) * hi⌋ ⊆ (Conf.ofFamilyPos S.family n).pts := by
    rintro lo hi ⟨s, hs, rfl, rfl⟩ j hj
    simp only [Conf.ofFamilyPos, Finset.mem_biUnion, List.mem_toFinset]
    exact ⟨s, hs, hj⟩
  by_cases h : f.b0 < f.a0
  · simp only [h, if_true]
    have hseg : ∃ s ∈ S.family.segments, s.lo = f.b0 ∧ s.hi = f.a0 := by
      refine ⟨f.segment, ?_, ?_, ?_⟩
      · simp only [SplitScheme.family, List.mem_map]; exact ⟨f, hf, rfl⟩
      · simp [GammaFactor.segment, h]
      · simp [GammaFactor.segment, h]
    have hsub' := hsub _ _ hseg
    rw [← Finset.prod_subset hsub' (fun j _ hj => by
      have : ¬ (f.b0 < (j : ℚ) / n ∧ (j : ℚ) / n ≤ f.a0) := fun hh =>
        hj ((mem_Ioc_floor_iff hn _ _ j).mpr hh)
      simp [this])]
    rw [runPoly, map_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hh := (mem_Ioc_floor_iff hn _ _ j).mp hj
    simp only [hh, and_self, if_true, zpow_natCast, map_pow]
  · simp only [h, if_false]
    have hlt : f.a0 < f.b0 := lt_of_le_of_ne (not_lt.mp h) hne
    have hseg : ∃ s ∈ S.family.segments, s.lo = f.a0 ∧ s.hi = f.b0 := by
      refine ⟨f.segment, ?_, ?_, ?_⟩
      · simp only [SplitScheme.family, List.mem_map]; exact ⟨f, hf, rfl⟩
      · simp [GammaFactor.segment, h]
      · simp [GammaFactor.segment, h]
    have hsub' := hsub _ _ hseg
    rw [← Finset.prod_subset hsub' (fun j _ hj => by
      have : ¬ (f.a0 < (j : ℚ) / n ∧ (j : ℚ) / n ≤ f.b0) := fun hh =>
        hj ((mem_Ioc_floor_iff hn _ _ j).mpr hh)
      simp [this])]
    rw [runPoly, map_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hh := (mem_Ioc_floor_iff hn _ _ j).mp hj
    simp only [hh, and_self, if_true, zpow_neg, zpow_natCast, map_pow]

theorem prod_zpow_list {α : Type*} (T : Finset ℤ) (x : ℤ → RatFunc K) (hx : ∀ j, x j ≠ 0)
    (l : List α) (e : α → ℤ → ℤ) :
    ∏ j ∈ T, x j ^ (l.map fun f => e f j).sum = (l.map fun f => ∏ j ∈ T, x j ^ e f j).prod := by
  induction l with
  | nil => simp
  | cons f l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [← ih, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => zpow_add₀ (hx j) _ _

/-- **The orientation link.**  The weight of the compiled family's `Conf` is the product of the Gamma
factors' run polynomials: roots at `t = −j`, so the summation variable is `t = k`
(`runTerm_eq_eval`: `Γ(k + b + L)/Γ(k + b)` is the zero run evaluated at `t = k`). -/
theorem SplitScheme.wtRF_eq (S : SplitScheme) (hS : S.Covers) {n : ℕ} (hn : 0 < n) :
    wtRF K (Conf.ofFamily S.family n).pts (Conf.ofFamily S.family n).ord =
      (S.factors.map (GammaFactor.rf K n)).prod := by
  have hx : ∀ j : ℤ, algebraMap K[X] (RatFunc K) (X + C ((j : ℤ) : K)) ≠ 0 := fun j =>
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 (Polynomial.X_add_C_ne_zero _)
  unfold wtRF Conf.ofFamily Conf.neg
  rw [Finset.prod_map]
  have h1 : ∀ j ∈ (Conf.ofFamilyPos S.family n).pts,
      algebraMap K[X] (RatFunc K) (X - C (((Equiv.neg ℤ).toEmbedding j : ℤ) : K)) ^
        (Conf.ofFamilyPos S.family n).ord (-((Equiv.neg ℤ).toEmbedding j)) =
      algebraMap K[X] (RatFunc K) (X + C ((j : ℤ) : K)) ^
        (S.factors.map fun f => f.signedOrder ((j : ℚ) / n)).sum := by
    intro j _
    have e1 : (X - C (((Equiv.neg ℤ).toEmbedding j : ℤ) : K) : K[X]) = X + C ((j : ℤ) : K) := by
      simp [sub_eq_add_neg]
    rw [e1]
    have e2 : (Conf.ofFamilyPos S.family n).ord (-((Equiv.neg ℤ).toEmbedding j)) =
        S.family.profile ((j : ℚ) / n) := by
      simp [Conf.ofFamilyPos]
    rw [e2, SplitScheme.profile_eq S hS]
  rw [Finset.prod_congr rfl h1, prod_zpow_list _ _ hx S.factors (fun f j => f.signedOrder ((j : ℚ) / n))]
  congr 1
  refine List.map_congr_left fun f hf => ?_
  obtain ⟨hm, hne⟩ := hS f hf
  exact prod_pts_signed S hn f hf hm hne

end

end CatalanCore.Uniform.Content.Generic.HOL
