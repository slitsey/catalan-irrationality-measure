module

public import CatalanCore.Uniform.Content.Generic.HOL.Frame
public import CatalanCore.Uniform.Content.Generic.HOL.Correct

@[expose] public section

/-!
# The Cauchy/Löwner frame as a construction: `Λ^nd` (ledger entry C07; [F2] Lemma 2.1)

**Löwner is Hankel on the nodes.**  For a frame `(R, C, f, d)` the node functional
`Λ^nd(F) = Σ_t f_t Res_t(F dz) + Σ_{t ∈ R ∩ C} d_t Res_t((z − t) F dz)` is the *construction* of `HOL/Construct`
(`Construction.form`) with points the nodes `R ∪ C`, pole order `−1` (`−2` at a double node), the weight of the
coefficient of `(z − t)^{-1}` equal to `f_t`, of `(z − t)^{-2}` equal to `d_t`, and no polynomial part
(`CauchyFrame.nodeConstruction`).  On the Lagrange test pair `ŵ_r = ∏_{r' ≠ r}(X − x_{r'})`,
`û_s = ∏_{s' ≠ s}(X − y_{s'})` it returns the Löwner matrix of the frame
(`nodeConstruction_form_lagr`, `gram_nodeForm_lagr`): `Φ(y, x) = Λ^nd(𝒴𝒳)`.  Since `ℒ(g) = Λ^nd(g/(π_R π_C))`
is a linear form on `K[X]`, `Φ` is the general Gram matrix `gram` of `UR/LocalForm` (a confluent Hankel form).
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial CatalanCore.Uniform.Content.Generic.UR

noncomputable section

variable {K : Type*} [Field K]

theorem locPoly_lin (a x : K) :
    locPoly a (X - C x) = HahnSeries.ofPowerSeries ℤ K (PowerSeries.X + PowerSeries.C (a - x)) := by
  unfold locPoly
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, taylorAlgHom_apply]
  simp [taylor_X, taylor_C]
  abel

theorem single_neg_one_pow (k : ℕ) :
    (HahnSeries.single (-1 : ℤ) (1 : K)) ^ k = HahnSeries.single (-(k : ℤ)) (1 : K) := by
  induction k with
  | zero => simp [← HahnSeries.single_zero_one]
  | succ k ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single]
    simp only [mul_one]
    rw [show -(k:ℤ) + -1 = -((k+1:ℕ):ℤ) by push_cast; ring]

/-- `Acoef` of `((X - x)⁻¹)^k`. -/
theorem acoef_inv_pow [CharZero K] (x a : ℤ) (k l : ℕ) (hl : 1 ≤ l) :
    Acoef (((algebraMap K[X] (RatFunc K)) (X - C ((x : ℤ) : K)))⁻¹ ^ k) a l =
      if a = x ∧ l = k then 1 else 0 := by
  unfold Acoef laurCoeff
  rw [locExp_eq_locHom, map_pow, map_inv₀, locHom_algebraMap, locPoly_lin]
  by_cases hax : a = x
  · subst hax
    have : (HahnSeries.ofPowerSeries ℤ K) (PowerSeries.X + PowerSeries.C (((a : ℤ) : K) - ((a : ℤ) : K))) =
        HahnSeries.single (1 : ℤ) (1 : K) := by
      simp [HahnSeries.ofPowerSeries_X]
    rw [this]
    have hinv : (HahnSeries.single (1 : ℤ) (1 : K))⁻¹ = HahnSeries.single (-1 : ℤ) 1 := by
      apply inv_eq_of_mul_eq_one_right
      rw [HahnSeries.single_mul_single]; simp [← HahnSeries.single_zero_one]
    rw [hinv, single_neg_one_pow, HahnSeries.coeff_single]
    by_cases hlk : l = k
    · subst hlk; simp
    · have : ¬ ((-(l : ℤ)) = -(k : ℤ)) := by omega
      simp [this, hlk]
  · have hδ : ((a : ℤ) : K) - ((x : ℤ) : K) ≠ 0 := by
      intro h0
      apply hax
      have : ((a : ℤ) : K) = ((x : ℤ) : K) := by linear_combination h0
      exact_mod_cast this
    have hinv : ((HahnSeries.ofPowerSeries ℤ K) (PowerSeries.X + PowerSeries.C (((a : ℤ) : K) - ((x : ℤ) : K))))⁻¹ =
        HahnSeries.ofPowerSeries ℤ K (facSer (((a : ℤ) : K) - ((x : ℤ) : K))) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul, facSer_mul _ hδ, map_one]
    rw [hinv, ← map_pow]
    have h1 : ((HahnSeries.ofPowerSeries ℤ K) (facSer (((a : ℤ) : K) - ((x : ℤ) : K)) ^ k)).coeff (-(l : ℤ)) = 0 := by
      rw [show (HahnSeries.ofPowerSeries ℤ K) (facSer (((a : ℤ) : K) - ((x : ℤ) : K)) ^ k) =
          ((facSer (((a : ℤ) : K) - ((x : ℤ) : K)) ^ k : PowerSeries K) : LaurentSeries K) from rfl,
        PowerSeries.coeff_coe]
      have hneg : (-(l : ℤ)) < 0 := by omega
      simp only [hneg, ↓reduceIte]
    rw [h1]
    simp [hax]


namespace CauchyFrame

/-- The pole order at a node: `−1` at a node of one side, `−2` at a double node. -/
def nodeOrd (F : CauchyFrame K) (t : ℤ) : ℤ :=
  -(((if t ∈ F.R then 1 else 0 : ℕ) : ℤ) + ((if t ∈ F.C then 1 else 0 : ℕ) : ℤ))

/-- **The frame as a construction** (Λ^nd of [F2] Lemma 2.1): poles at the nodes, the weight of the
coefficient of `(t − a)^{-1}` is `f_a` and of `(t − a)^{-2}` is `d_a`; no polynomial part. -/
def nodeConstruction (F : CauchyFrame K) : Construction K where
  pts := F.nodes
  ord := F.nodeOrd
  w := fun t l => if l = 1 then F.f t else F.d t
  Lc := 0

/-- The Lagrange numerators `∏_{r' ≠ r} (X − x_{r'})`. -/
def lagrR (F : CauchyFrame K) (r : Fin F.n) : K[X] :=
  ∏ r' ∈ Finset.univ.erase r, (Polynomial.X - Polynomial.C (((F.xs r' : ℤ)) : K))

def lagrC (F : CauchyFrame K) (s : Fin F.n) : K[X] :=
  ∏ s' ∈ Finset.univ.erase s, (Polynomial.X - Polynomial.C (((F.ys s' : ℤ)) : K))

end CauchyFrame

/-- `A^{[b ∈ S]}` products over a larger set. -/
theorem prod_pow_ind {ι : Type*} [DecidableEq ι] {M : Type*} [CommMonoid M] (S N : Finset ι)
    (hSN : S ⊆ N) (A : ι → M) :
    ∏ b ∈ N, A b ^ (if b ∈ S then 1 else 0 : ℕ) = ∏ b ∈ S, A b := by
  symm
  have h1 : ∏ b ∈ S, A b = ∏ b ∈ S, A b ^ (if b ∈ S then 1 else 0 : ℕ) :=
    Finset.prod_congr rfl fun b hb => by simp [hb]
  rw [h1]
  exact Finset.prod_subset hSN (fun b _ hb => by simp [hb])

theorem acoef_add (F G : RatFunc K) (a : ℤ) (l : ℕ) : Acoef (F + G) a l = Acoef F a l + Acoef G a l := by
  unfold Acoef laurCoeff
  rw [locExp_eq_locHom, locExp_eq_locHom, locExp_eq_locHom, map_add, HahnSeries.coeff_add]

theorem acoef_sub (F G : RatFunc K) (a : ℤ) (l : ℕ) : Acoef (F - G) a l = Acoef F a l - Acoef G a l := by
  unfold Acoef laurCoeff
  rw [locExp_eq_locHom, locExp_eq_locHom, locExp_eq_locHom, map_sub, HahnSeries.coeff_sub]

theorem acoef_const_mul (c : K) (F : RatFunc K) (a : ℤ) (l : ℕ) :
    Acoef (algebraMap K (RatFunc K) c * F) a l = c * Acoef F a l := by
  unfold Acoef laurCoeff
  rw [locExp_eq_locHom, locExp_eq_locHom, map_mul]
  have : locHom ((a : ℤ) : K) (algebraMap K (RatFunc K) c) = HahnSeries.C c := by
    rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), locHom_algebraMap]
    unfold locPoly
    simp
  rw [this]
  simp

namespace CauchyFrame

/-- `π_R = ∏_r (X − x_r)`. -/
def piR (F : CauchyFrame K) : K[X] := ∏ r : Fin F.n, (Polynomial.X - Polynomial.C (((F.xs r : ℤ)) : K))
def piC (F : CauchyFrame K) : K[X] := ∏ s : Fin F.n, (Polynomial.X - Polynomial.C (((F.ys s : ℤ)) : K))

theorem piR_ne_zero (F : CauchyFrame K) : F.piR ≠ 0 :=
  (Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _).ne_zero
theorem piC_ne_zero (F : CauchyFrame K) : F.piC ≠ 0 :=
  (Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _).ne_zero

theorem wtRF_node (F : CauchyFrame K) :
    wtRF K F.nodes F.nodeOrd =
      (algebraMap K[X] (RatFunc K) F.piR)⁻¹ * (algebraMap K[X] (RatFunc K) F.piC)⁻¹ := by
  classical
  set A : ℤ → RatFunc K := fun b => algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C ((b : ℤ) : K)) with hA
  have hA0 : ∀ b, A b ≠ 0 := fun b => by
    simp only [hA]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (Polynomial.X_sub_C_ne_zero _)
  unfold wtRF
  have e1 : ∏ b ∈ F.nodes, A b ^ F.nodeOrd b =
      (∏ b ∈ F.nodes, A b ^ (if b ∈ F.R then 1 else 0 : ℕ))⁻¹ *
        (∏ b ∈ F.nodes, A b ^ (if b ∈ F.C then 1 else 0 : ℕ))⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    unfold nodeOrd
    rw [zpow_neg, zpow_add₀ (hA0 b), zpow_natCast, zpow_natCast, mul_inv]
  have hR : ∏ b ∈ F.nodes, A b ^ (if b ∈ F.R then 1 else 0 : ℕ) = algebraMap K[X] (RatFunc K) F.piR := by
    rw [prod_pow_ind F.R F.nodes Finset.subset_union_left, R, Finset.prod_image (fun x _ y _ h => F.hxs h)]
    simp [piR, hA, map_prod]
  have hC : ∏ b ∈ F.nodes, A b ^ (if b ∈ F.C then 1 else 0 : ℕ) = algebraMap K[X] (RatFunc K) F.piC := by
    rw [prod_pow_ind F.C F.nodes Finset.subset_union_right, C, Finset.prod_image (fun x _ y _ h => F.hys h)]
    simp [piC, hA, map_prod]
  rw [e1, hR, hC]

end CauchyFrame

namespace CauchyFrame

/-- `ℓ_b = (z − b)⁻¹` as a rational function. -/
def ell (b : ℤ) : RatFunc K := (algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C ((b : ℤ) : K)))⁻¹

theorem lagrR_ne_zero (F : CauchyFrame K) (r : Fin F.n) : F.lagrR r ≠ 0 :=
  (Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _).ne_zero
theorem lagrC_ne_zero (F : CauchyFrame K) (s : Fin F.n) : F.lagrC s ≠ 0 :=
  (Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _).ne_zero

/-- **The Lagrange test function against the node weight is the Cauchy pair**:
`ŵ_r û_s / (π_R π_C) = 1/((z − x_r)(z − y_s))`. -/
theorem lagr_mul_wtRF (F : CauchyFrame K) (r s : Fin F.n) :
    algebraMap K[X] (RatFunc K) (F.lagrR r * F.lagrC s) * wtRF K F.nodes F.nodeOrd =
      ell (F.xs r) * ell (F.ys s) := by
  have hR : F.piR = (Polynomial.X - Polynomial.C (((F.xs r : ℤ)) : K)) * F.lagrR r :=
    (Finset.mul_prod_erase Finset.univ (fun r' => Polynomial.X - Polynomial.C (((F.xs r' : ℤ)) : K))
      (Finset.mem_univ r)).symm
  have hC : F.piC = (Polynomial.X - Polynomial.C (((F.ys s : ℤ)) : K)) * F.lagrC s :=
    (Finset.mul_prod_erase Finset.univ (fun s' => Polynomial.X - Polynomial.C (((F.ys s' : ℤ)) : K))
      (Finset.mem_univ s)).symm
  rw [wtRF_node, hR, hC]
  simp only [map_mul, ell]
  have h1 : algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C (((F.xs r : ℤ)) : K)) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (Polynomial.X_sub_C_ne_zero _)
  have h2 : algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C (((F.ys s : ℤ)) : K)) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (Polynomial.X_sub_C_ne_zero _)
  have h3 : algebraMap K[X] (RatFunc K) (F.lagrR r) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (F.lagrR_ne_zero r)
  have h4 : algebraMap K[X] (RatFunc K) (F.lagrC s) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (F.lagrC_ne_zero s)
  field_simp

end CauchyFrame

namespace CauchyFrame

theorem acoef_ell_pow [CharZero K] (x a : ℤ) (k l : ℕ) (hl : 1 ≤ l) :
    Acoef (ell (K := K) x ^ k) a l = if a = x ∧ l = k then 1 else 0 :=
  acoef_inv_pow x a k l hl

theorem poleOrdC_nodeOrd_R (F : CauchyFrame K) {t : ℤ} (h : t ∈ F.R) :
    1 ≤ poleOrdC F.nodeOrd t := by
  unfold poleOrdC nodeOrd
  simp [h]
  split_ifs <;> omega

theorem poleOrdC_nodeOrd_C (F : CauchyFrame K) {t : ℤ} (h : t ∈ F.C) :
    1 ≤ poleOrdC F.nodeOrd t := by
  unfold poleOrdC nodeOrd
  simp [h]
  split_ifs <;> omega

theorem poleOrdC_nodeOrd_RC (F : CauchyFrame K) {t : ℤ} (h1 : t ∈ F.R) (h2 : t ∈ F.C) :
    poleOrdC F.nodeOrd t = 2 := by
  unfold poleOrdC nodeOrd
  simp [h1, h2]

/-- The sum over the poles of a single coefficient. -/
theorem sum_ell_pow [CharZero K] (F : CauchyFrame K) (x : ℤ) (k : ℕ) (hk : 1 ≤ k) (hx : x ∈ F.nodes)
    (hm : k ≤ poleOrdC F.nodeOrd x) :
    ∑ a ∈ F.nodes, ∑ l ∈ Finset.Icc 1 (poleOrdC F.nodeOrd a),
        Acoef (ell (K := K) x ^ k) a l * F.nodeConstruction.w a l = F.nodeConstruction.w x k := by
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single k]
    · rw [acoef_ell_pow x x k k hk]; simp
    · intro l hl hlk
      rw [acoef_ell_pow x x k l (Finset.mem_Icc.mp hl).1]
      simp [hlk]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨hk, hm⟩) hnot
  · intro b _ hb
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [acoef_ell_pow x b k l (Finset.mem_Icc.mp hl).1]
    simp [hb]
  · intro hnot
    exact absurd hx hnot

end CauchyFrame

namespace CauchyFrame

theorem ell_mul_ell [CharZero K] {x y : ℤ} (hxy : x ≠ y) :
    ell (K := K) x * ell y = algebraMap K (RatFunc K) ((((y - x : ℤ)) : K)⁻¹) * (ell y - ell x) := by
  have hne : (((y - x : ℤ)) : K) ≠ 0 := by
    have : y - x ≠ 0 := fun h0 => hxy (by omega)
    exact_mod_cast this
  set u := algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C ((x : ℤ) : K)) with hu
  set w := algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C ((y : ℤ) : K)) with hw
  have hu0 : u ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (Polynomial.X_sub_C_ne_zero _)
  have hw0 : w ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (Polynomial.X_sub_C_ne_zero _)
  have hd : u - w = algebraMap K (RatFunc K) (((y - x : ℤ)) : K) := by
    rw [hu, hw, ← map_sub, IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
    congr 1
    rw [Polynomial.algebraMap_eq]
    push_cast
    rw [C_sub]; ring
  have hd0 : u - w ≠ 0 := by
    rw [hd]
    exact (map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).mpr hne
  rw [map_inv₀, ← hd]
  unfold ell
  rw [← hu, ← hw]
  field_simp

end CauchyFrame

namespace CauchyFrame

/-- **Lemma 2.1 of [F2] in Lean** (the node form is the Löwner matrix): the construction form of the frame on
the Lagrange test pair `ŵ_r û_s` is the Löwner matrix entry
`Λ^nd(𝒴𝒳) = Φ[x_r, y_s]`, `Λ^nd(F) = Σ_t f_t Res_t F + Σ_t d_t Res_t((z − t) F)`. -/
theorem nodeConstruction_form_lagr [CharZero K] (F : CauchyFrame K) (r s : Fin F.n) :
    F.nodeConstruction.form (F.lagrR r * F.lagrC s) = F.lowner r s := by
  have hxN := F.xs_mem_nodes r
  have hyN := F.ys_mem_nodes s
  have hxR : F.xs r ∈ F.R := Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
  have hyC : F.ys s ∈ F.C := Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
  show (∑ a ∈ F.nodes, ∑ l ∈ Finset.Icc 1 (poleOrdC F.nodeOrd a),
      Acoef (algebraMap K[X] (RatFunc K) (F.lagrR r * F.lagrC s) * wtRF K F.nodes F.nodeOrd) a l *
        F.nodeConstruction.w a l) +
    (0 : K[X] →ₗ[K] K) (polyPart (algebraMap K[X] (RatFunc K) (F.lagrR r * F.lagrC s) *
        wtRF K F.nodes F.nodeOrd)) = _
  rw [LinearMap.zero_apply, add_zero, lagr_mul_wtRF]
  by_cases h : F.xs r = F.ys s
  · rw [lowner_apply_diag F r s h]
    have hl : ell (K := K) (F.ys s) = ell (F.xs r) := by rw [h]
    rw [hl, ← sq, sum_ell_pow F (F.xs r) 2 (by norm_num) hxN
      (by rw [poleOrdC_nodeOrd_RC F hxR (h ▸ hyC)])]
    simp [nodeConstruction]
  · rw [ell_mul_ell h, lowner_apply_ne F r s h]
    have e : ∀ a l, Acoef (algebraMap K (RatFunc K) ((((F.ys s - F.xs r : ℤ)) : K)⁻¹) *
          (ell (F.ys s) - ell (F.xs r))) a l * F.nodeConstruction.w a l =
        (((F.ys s - F.xs r : ℤ)) : K)⁻¹ * (Acoef (ell (K := K) (F.ys s) ^ 1) a l * F.nodeConstruction.w a l -
          Acoef (ell (K := K) (F.xs r) ^ 1) a l * F.nodeConstruction.w a l) := by
      intro a l
      rw [acoef_const_mul, acoef_sub, pow_one, pow_one]
      ring
    simp only [e, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [sum_ell_pow F (F.ys s) 1 le_rfl hyN (poleOrdC_nodeOrd_C F hyC),
      sum_ell_pow F (F.xs r) 1 le_rfl hxN (poleOrdC_nodeOrd_R F hxR)]
    simp [nodeConstruction]

end CauchyFrame


namespace CauchyFrame

/-- The frame's node form as a linear form on `K[X]` (`Construction.form` of `nodeConstruction`, whose
polynomial part vanishes): `g ↦ Σ_t Σ_l A_{t,l}(g/(π_R π_C)) w(t, l)`. -/
def nodeForm (F : CauchyFrame K) : PolyForm K where
  toFun g := F.nodeConstruction.form g
  map_add' g₁ g₂ := by
    have e : ∀ g : K[X], F.nodeConstruction.form g =
        ∑ a ∈ F.nodes, ∑ l ∈ Finset.Icc 1 (poleOrdC F.nodeOrd a),
          Acoef (algebraMap K[X] (RatFunc K) g * wtRF K F.nodes F.nodeOrd) a l * F.nodeConstruction.w a l :=
      fun g => by
        show _ + (0 : K[X] →ₗ[K] K) _ = _
        rw [LinearMap.zero_apply, add_zero]
        rfl
    simp only [e, map_add, add_mul, acoef_add, Finset.sum_add_distrib]
  map_smul' c g := by
    have e : ∀ g : K[X], F.nodeConstruction.form g =
        ∑ a ∈ F.nodes, ∑ l ∈ Finset.Icc 1 (poleOrdC F.nodeOrd a),
          Acoef (algebraMap K[X] (RatFunc K) g * wtRF K F.nodes F.nodeOrd) a l * F.nodeConstruction.w a l :=
      fun g => by
        show _ + (0 : K[X] →ₗ[K] K) _ = _
        rw [LinearMap.zero_apply, add_zero]
        rfl
    have hc : algebraMap K[X] (RatFunc K) (c • g) = algebraMap K (RatFunc K) c * algebraMap K[X] (RatFunc K) g := by
      rw [Polynomial.smul_eq_C_mul, map_mul, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
    simp only [e, RingHom.id_apply, smul_eq_mul, hc, mul_assoc, acoef_const_mul, Finset.mul_sum]

/-- **The frame's Löwner matrix is the Gram matrix of its node form on the Lagrange families**
(`UR/LocalForm.gram`; [F2] Lemma 2.1: Löwner is a confluent Hankel form). -/
theorem gram_nodeForm_lagr [CharZero K] (F : CauchyFrame K) :
    gram F.nodeForm F.lagrR F.lagrC = F.lowner := by
  ext r s
  exact nodeConstruction_form_lagr F r s

end CauchyFrame

end

end CatalanCore.Uniform.Content.Generic.HOL
