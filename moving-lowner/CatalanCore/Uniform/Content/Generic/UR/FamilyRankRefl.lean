module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import CatalanCore.Uniform.Content.Generic.UR.FamilyFormRefl
public import CatalanCore.Uniform.Content.Generic.UR.FamilyRank

@[expose] public section

/-!
# Row L1 on a reflected family, with the rank truncation ([F1] Thm 3.1 (5) and (7), audit A5)

`ur_L1_refl` / `ur_L1_ramified` (`UR/FamilyFormRefl`) state the full list of `h` rungs.  The paper's L1
truncates at the class rank: `dim_C = Σ_{x₀ ∈ C pole} |ε_{x₀}|`, counted on the x-class `r` only (once on
the y-class `{r, −r}`), and at the ramified class `0` the count is `⌈|ε₀|/2⌉ + Σ_{k ≥ 1} ord`.

* The rank bound.  For the y-class matrix `reflMat` of an x-class `r` with `p ∤ 2r`, every minor of size
  `> D_r = Σ_{a ∈ cls p r} poleOrd a` vanishes (`reflMat_minor_eq_zero_conf`), and `D_r ≤ δ(C).dim`
  (`rank_le_dim_refl`): the even test functions `P(x²)` have the jets at `−a` determined by the jets at `a`,
  so the columns of the jet matrix at the class `−r` are `±` the columns at the class `r`.  For the ramified
  class `0`, the jets at `−a` are those at `a` and the odd jets at `0` of an even function vanish
  (`reflMatRam_minor_eq_zero_conf`); the bound is `⌈poleOrd 0 / 2⌉ + Σ_{a>0} poleOrd a ≤ ramDim`
  (`ramDim`, `rank_ram_le_ramDim`).
* The truncated statements `ur_L1_refl_trunc`, `ur_L1_ramified_trunc` (rung lists of length
  `min h δ(C).dim`, `min h ramDim`), and the implications to the untruncated `ur_L1_refl`,
  `ur_L1_ramified` (`ur_L1_refl_of_trunc`, `ur_L1_ramified_of_trunc`).
* The validation lemma of the mirror germ, `reflectGerm_polyGerms`.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Polynomial

noncomputable section

/-! ### Linear algebra: minors of a product whose left factor has few distinct columns -/

section Gen

variable {K : Type*} [Field K]

/-- If every column of `A` is `0` or a scalar multiple of a column indexed by `S`, every minor of `A * W`
of size `> |S|` vanishes. -/
theorem det_submatrix_zero_of_cols {h : ℕ} {ι : Type*} [Fintype ι] (A : Matrix (Fin h) ι K)
    (W : Matrix ι (Fin h) K) (S : Finset ι)
    (hS : ∀ x, (∀ r, A r x = 0) ∨ ∃ y ∈ S, ∃ l : K, ∀ r, A r x = l * A r y)
    {j : ℕ} (hj : S.card < j) (f g : Fin j → Fin h) : ((A * W).submatrix f g).det = 0 := by
  classical
  by_contra hd
  have hH : (A * W).submatrix f g = (A.submatrix f id) * (W.submatrix id g) := by
    ext i k
    simp [Matrix.mul_apply]
  have hu : IsUnit ((A * W).submatrix f g) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have h1 := Matrix.rank_of_isUnit _ hu
  have h2 : ((A * W).submatrix f g).rank ≤ (A.submatrix f id).rank := by
    rw [hH]
    exact Matrix.rank_mul_le_left _ _
  have h3 : (A.submatrix f id).rank ≤ S.card := by
    rw [← Matrix.finrank_span_range_col]
    have hle : Submodule.span K (Set.range (A.submatrix f id).col) ≤
        Submodule.span K (((S.image (A.submatrix f id).col : Finset (Fin j → K))) : Set (Fin j → K)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      rcases hS x with h0 | ⟨y, hy, l, hl⟩
      · have : (A.submatrix f id).col x = 0 := by
          ext i
          simp [h0]
        rw [this]
        exact Submodule.zero_mem _
      · have : (A.submatrix f id).col x = l • (A.submatrix f id).col y := by
          ext i
          simp [hl]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
          exact ⟨y, hy, rfl⟩))
    refine (Submodule.finrank_mono hle).trans ?_
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  simp only [Fintype.card_fin] at h1
  omega

variable {v : AddValuation K (WithTop ℤ)}

/-- A rung relation with the first `m` rungs of a weight is a relation with the first `m'` rungs, `m ≤ m'`. -/
theorem MinorRel.mono_fin {ι n : Type*} {m m' : ℕ} (hm : m ≤ m') (w : ℕ → ℤ) {H : Matrix ι n K}
    (h : MinorRel v (fun i : Fin m => w i) H) : MinorRel v (fun i : Fin m' => w i) H := by
  intro j f g
  rcases h j f g with h0 | ⟨S, hS, -, hv⟩
  · exact Or.inl h0
  · refine Or.inr ⟨S.map (Fin.castLEEmb hm), by simp [hS], fun _ _ => trivial, ?_⟩
    rw [Finset.sum_map]
    simpa using hv

/-- **Truncation of a rung relation at the rank.**  A relation with the `h` rungs `w 0, …, w (h-1)` of a
monotone weight, for a matrix whose minors of size `> m` vanish, is a relation with the first `m ≤ h` rungs. -/
theorem MinorRel.trunc_fin {h m : ℕ} (hm : m ≤ h) (w : ℕ → ℤ) (hw : Monotone w)
    {H : Matrix (Fin h) (Fin h) K} (hH : MinorRel v (fun i : Fin h => w i) H)
    (hz : ∀ j, m < j → ∀ f g : Fin j → Fin h, (H.submatrix f g).det = 0) :
    MinorRel v (fun i : Fin m => w i) H := by
  intro j f g
  by_cases hj : j ≤ m
  · rcases hH j f g with h0 | ⟨S, hS, -, hv⟩
    · exact Or.inl h0
    · refine Or.inr ⟨(Finset.univ : Finset (Fin j)).map (Fin.castLEEmb hj), by simp,
        fun _ _ => trivial, ?_⟩
      refine le_trans (WithTop.coe_le_coe.mpr ?_) hv
      have := sum_range_le_sum_of_monotone w hw
        (S.map ⟨fun i : Fin h => (i : ℕ), Fin.val_injective⟩)
      rw [Finset.card_map, hS, Finset.sum_map] at this
      rw [Finset.sum_map]
      simp only [Fin.castLEEmb_apply, Fin.val_castLE, Function.Embedding.coeFn_mk] at this ⊢
      rw [Fin.sum_univ_eq_sum_range w j]
      exact this
  · exact Or.inl (hz j (by omega) f g)

end Gen

/-! ### The Taylor expansion of an even polynomial at `−a`, and the mirror germ -/

section Sym

variable {K : Type*} [Field K]

lemma coeff_comp_neg_X (f : K[X]) (k : ℕ) : (f.comp (-X)).coeff k = (-1) ^ k * f.coeff k := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp, coeff_add, hp, hq, mul_add]
  | monomial n a =>
    have e : ((-1 : K[X])) ^ n = C ((-1 : K) ^ n) := by rw [map_pow, map_neg, map_one]
    rw [monomial_comp, neg_pow (X : K[X]) n, e, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases hkn : k = n
    · subst hkn
      simp [mul_comm]
    · simp [hkn, Ne.symm hkn]

lemma taylor_neg_comp (a : K) (g : K[X]) :
    (taylor (-a) g).comp (-X) = taylor a (g.comp (-X)) := by
  rw [taylor_apply, taylor_apply, comp_assoc, comp_assoc]
  congr 1
  simp only [add_comp, X_comp, C_comp, neg_comp, map_neg]
  ring

/-- The Taylor coefficients at `−a` and at `a` of `g` and `g(−x)`. -/
lemma coeff_taylor_neg (a : K) (g : K[X]) (k : ℕ) :
    (-1 : K) ^ k * (taylor (-a) g).coeff k = (taylor a (g.comp (-X))).coeff k := by
  have h := congrArg (fun q => q.coeff k) (taylor_neg_comp a g)
  simp only [coeff_comp_neg_X] at h
  exact h

lemma expand_two_comp_neg_X (Q : K[X]) : (expand K 2 Q).comp (-X) = expand K 2 Q := by
  rw [expand_eq_comp_X_pow, comp_assoc]
  congr 1
  simp [X_pow_comp, neg_sq]

/-- **The validation lemma of the mirror germ** (core 1c, A6): the reflected germ of a polynomial test
function is the germ of the reflected polynomial, `g(−x)`. -/
theorem reflectGerm_polyGerms (g : K[X]) :
    reflectGerm (polyGerms g) = polyGerms (g.comp (-X)) := by
  funext a
  ext i
  show PowerSeries.coeff i (flipSeries (polyGerms g (-a))) =
    PowerSeries.coeff i (polyGerms (g.comp (-X)) a)
  simp only [flipSeries, polyGerms, LinearMap.pi_apply, jetGerm, LinearMap.coe_mk, AddHom.coe_mk,
    PowerSeries.coeff_mk, Int.cast_neg]
  exact coeff_taylor_neg (a : K) g i

/-- The jets of an even polynomial `Q(x²)` at `−a` and at `a`: `[u^k] = (−1)^k [u^k]`. -/
lemma germ_symm_expand (Q : K[X]) (a : ℤ) (k : ℕ) :
    PowerSeries.coeff k (polyGerms (expand K 2 Q) a) =
      (-1) ^ k * PowerSeries.coeff k (polyGerms (expand K 2 Q) (-a)) := by
  simp only [polyGerms, LinearMap.pi_apply, jetGerm, LinearMap.coe_mk, AddHom.coe_mk,
    PowerSeries.coeff_mk, Int.cast_neg]
  rw [coeff_taylor_neg, expand_two_comp_neg_X]

/-- The odd jets of an even polynomial `Q(x²)` at `0` vanish. -/
lemma germ_odd_expand (Q : K[X]) (k : ℕ) (hk : k % 2 = 1) :
    PowerSeries.coeff k (polyGerms (expand K 2 Q) 0) = 0 := by
  simp only [polyGerms, LinearMap.pi_apply, jetGerm, LinearMap.coe_mk, AddHom.coe_mk,
    PowerSeries.coeff_mk, Int.cast_zero, taylor_zero, LinearMap.id_apply]
  rw [coeff_expand (by norm_num), if_neg (by omega)]

lemma mono_aff (e c : ℤ) (hc : 0 ≤ c) : Monotone (fun i : ℕ => e + c * (i : ℤ)) := by
  intro a b hab
  show e + c * (a : ℤ) ≤ e + c * (b : ℤ)
  have : (a : ℤ) ≤ b := by exact_mod_cast hab
  nlinarith

lemma qFam_eq_prodFam (K : Type*) [Field K] (h : ℕ) :
    qFam (Polynomial.X ^ 2 : K[X]) h =
      prodFam (fun r : Fin h => polyGerms (expand K 2 ((X : K[X]) ^ (r : ℕ))))
        (fun s : Fin h => polyGerms (expand K 2 ((X : K[X]) ^ (s : ℕ)))) := by
  funext r s a
  simp only [qFam, prodFam, polyGerms, LinearMap.pi_apply]
  rw [← jetGerm_mul]
  have hP : ((X : K[X]) ^ 2) ^ ((r : ℕ) + (s : ℕ)) =
      expand K 2 ((X : K[X]) ^ (r : ℕ)) * expand K 2 ((X : K[X]) ^ (s : ℕ)) := by
    rw [map_pow, map_pow, expand_X, ← pow_add]
  rw [hP]

end Sym

/-! ### The rank bound: minors of the reflected class matrices -/

section Rank

variable {K : Type*} [Field K]

/-- **Rank bound of a generic reflected y-class.**  If the point set and the orders of `conf` are
symmetric and the test functions have the symmetric jets `[u^k] f_r(a) = (−1)^k [u^k] f_r(−a)`, then every
minor of the Gram matrix of `ℒ_ρ + ℒ_{−ρ}` of size `> Σ_{a ∈ cls ρ} poleOrd a` vanishes: the columns of
the jet matrix at `−ρ` are `±` those at `ρ` (the class is counted once, [F1] A5). -/
theorem reflGram_det_eq_zero {conf : Conf} (hpts : ∀ a ∈ conf.pts, -a ∈ conf.pts)
    (hord : ∀ a, conf.ord (-a) = conf.ord a) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (p : ℕ) (ρ : ℤ)
    {h : ℕ} (f g : Fin h → Germs K)
    (hf : ∀ r (a : ℤ) (k : ℕ),
      PowerSeries.coeff k (f r a) = (-1) ^ k * PowerSeries.coeff k (f r (-a)))
    {j : ℕ} (hj : ∑ a ∈ conf.cls p ρ, conf.poleOrd a < j) (f' g' : Fin j → Fin h) :
    ((gramG (classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ)) (prodFam f g)).submatrix
      f' g').det = 0 := by
  classical
  have e : gramG (classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ)) (prodFam f g) =
      gramG (classFormG conf J Ω c p ρ) (prodFam f g) +
        gramG (classFormG conf J Ω c p (-ρ)) (prodFam f g) := by
    ext r s
    simp [gramG]
  rw [e, classGram_factor conf J Ω c p ρ f g, classGram_factor conf J Ω c p (-ρ) f g,
    ← Matrix.fromCols_mul_fromRows]
  refine det_submatrix_zero_of_cols _ _
    ((Finset.univ : Finset (JetIdx conf p ρ)).map Function.Embedding.inl) ?_ ?_ f' g'
  · intro x
    right
    rcases x with y | ⟨⟨a', ha'⟩, k⟩
    · exact ⟨Sum.inl y, by simp, 1, fun r => by simp⟩
    · have hmem : -a' ∈ conf.cls p ρ :=
        Conf.mem_cls.mpr ⟨hpts a' (Conf.mem_cls.mp ha').1,
          (emod_neg_iff p a' ρ).mpr (Conf.mem_cls.mp ha').2⟩
      have hk' : (k : ℕ) < conf.poleOrd (-a') := by
        have := k.2
        unfold Conf.poleOrd at this ⊢
        rw [hord]
        exact this
      refine ⟨Sum.inl ⟨⟨-a', hmem⟩, ⟨k, hk'⟩⟩, by simp, (-1) ^ (k : ℕ), fun r => ?_⟩
      simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.of_apply]
      exact hf r a' k
  · rw [Finset.card_map, Finset.card_univ, card_jetIdx]
    exact hj

lemma sum_fin_even (m : ℕ) : ∑ k : Fin m, (if (k : ℕ) % 2 = 0 then 1 else 0 : ℕ) = (m + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k % 2 = 0 then 1 else 0) m]
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; split_ifs <;> omega

/-- **Rank bound of the ramified class `0`.**  The jets at `−a` are `±` those at `a`, and the odd jets at
`0` of an even function vanish: the minors of size `> ⌈poleOrd 0 / 2⌉ + Σ_{a > 0} poleOrd a` vanish. -/
theorem reflRamGram_det_eq_zero {conf : Conf} (hpts : ∀ a ∈ conf.pts, -a ∈ conf.pts)
    (hord : ∀ a, conf.ord (-a) = conf.ord a) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (p : ℕ)
    {h : ℕ} (f g : Fin h → Germs K)
    (hf : ∀ r (a : ℤ) (k : ℕ),
      PowerSeries.coeff k (f r a) = (-1) ^ k * PowerSeries.coeff k (f r (-a)))
    (hodd : ∀ r (k : ℕ), k % 2 = 1 → PowerSeries.coeff k (f r 0) = 0) {j : ℕ}
    (hj : (conf.poleOrd 0 + 1) / 2 + ∑ a ∈ (conf.cls p 0).filter (fun a => 0 < a), conf.poleOrd a < j)
    (f' g' : Fin j → Fin h) :
    ((gramG (classFormG conf J Ω c p 0) (prodFam f g)).submatrix f' g').det = 0 := by
  classical
  rw [classGram_factor conf J Ω c p 0 f g]
  refine det_submatrix_zero_of_cols _ _
    (Finset.univ.filter (fun x : JetIdx conf p 0 => 0 < x.1.1 ∨ (x.1.1 = 0 ∧ (x.2 : ℕ) % 2 = 0)))
    ?_ ?_ f' g'
  · intro x
    obtain ⟨⟨a, ha⟩, k⟩ := x
    by_cases hpos : 0 < a
    · right
      exact ⟨⟨⟨a, ha⟩, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hpos⟩, 1,
        fun r => by simp⟩
    by_cases h0 : a = 0
    · subst h0
      by_cases hk : (k : ℕ) % 2 = 0
      · right
        exact ⟨⟨⟨0, ha⟩, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, hk⟩⟩, 1,
          fun r => by simp⟩
      · left
        intro r
        simp only [Matrix.of_apply]
        exact hodd r k (by omega)
    · right
      have hneg : a < 0 := by omega
      have hmem : -a ∈ conf.cls p 0 :=
        Conf.mem_cls.mpr ⟨hpts a (Conf.mem_cls.mp ha).1,
          (emod_neg_iff p a 0).mpr (by rw [neg_zero]; exact (Conf.mem_cls.mp ha).2)⟩
      have hk' : (k : ℕ) < conf.poleOrd (-a) := by
        have := k.2
        unfold Conf.poleOrd at this ⊢
        rw [hord]
        exact this
      refine ⟨⟨⟨-a, hmem⟩, ⟨k, hk'⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (show 0 < -a by omega)⟩, (-1) ^ (k : ℕ),
        fun r => ?_⟩
      simp only [Matrix.of_apply]
      exact hf r a k
  · refine lt_of_le_of_lt ?_ hj
    rw [Finset.card_filter, Fintype.sum_sigma]
    have h1 : ∀ a : ↥(conf.cls p 0),
        ∑ k : Fin (conf.poleOrd a.1),
          (if (0 < a.1 ∨ (a.1 = 0 ∧ (k : ℕ) % 2 = 0)) then 1 else 0 : ℕ) ≤
        (if 0 < a.1 then conf.poleOrd a.1 else 0) +
          (if a.1 = 0 then (conf.poleOrd 0 + 1) / 2 else 0) := by
      rintro ⟨a, ha⟩
      by_cases hpos : 0 < a
      · simp only [hpos, true_or, if_true]
        calc ∑ k : Fin (conf.poleOrd a), (1 : ℕ) = conf.poleOrd a := by simp
          _ ≤ _ := Nat.le_add_right _ _
      by_cases h0 : a = 0
      · subst h0
        calc ∑ k : Fin (conf.poleOrd 0),
              (if (0 < (0 : ℤ) ∨ ((0 : ℤ) = 0 ∧ (k : ℕ) % 2 = 0)) then 1 else 0 : ℕ)
            = ∑ k : Fin (conf.poleOrd 0), (if (k : ℕ) % 2 = 0 then 1 else 0 : ℕ) :=
              Finset.sum_congr rfl (fun k _ => by simp)
          _ = (conf.poleOrd 0 + 1) / 2 := sum_fin_even _
          _ ≤ _ := by simp
      · simp [hpos, h0]
    have h2 : ∑ a : ↥(conf.cls p 0), ((if 0 < a.1 then conf.poleOrd a.1 else 0) +
          (if a.1 = 0 then (conf.poleOrd 0 + 1) / 2 else 0)) =
        ∑ a ∈ conf.cls p 0, ((if 0 < a then conf.poleOrd a else 0) +
          (if a = 0 then (conf.poleOrd 0 + 1) / 2 else 0)) :=
      Finset.sum_coe_sort (conf.cls p 0) (fun a => (if 0 < a then conf.poleOrd a else 0) +
          (if a = 0 then (conf.poleOrd 0 + 1) / 2 else 0))
    have h3 : ∑ a ∈ conf.cls p 0, (if a = 0 then (conf.poleOrd 0 + 1) / 2 else 0) ≤
        (conf.poleOrd 0 + 1) / 2 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> omega
    have h4 : ∑ a ∈ conf.cls p 0, (if 0 < a then conf.poleOrd a else 0) =
        ∑ a ∈ (conf.cls p 0).filter (fun a => 0 < a), conf.poleOrd a := by
      rw [Finset.sum_filter]
    calc _ ≤ ∑ a : ↥(conf.cls p 0), ((if 0 < a.1 then conf.poleOrd a.1 else 0) +
          (if a.1 = 0 then (conf.poleOrd 0 + 1) / 2 else 0)) :=
          Finset.sum_le_sum fun a _ => h1 a
      _ = _ := h2
      _ = ∑ a ∈ conf.cls p 0, (if 0 < a then conf.poleOrd a else 0) +
          ∑ a ∈ conf.cls p 0, (if a = 0 then (conf.poleOrd 0 + 1) / 2 else 0) :=
          Finset.sum_add_distrib
      _ ≤ _ := by rw [h4]; omega

end Rank

/-! ### The class rank against the datum `δ(C)` of a reflected family -/

section Datum

lemma ofFamilyRefl_pts_neg (F : NodeFamily) (n : ℕ) {a : ℤ} (ha : a ∈ (Conf.ofFamilyRefl F n).pts) :
    -a ∈ (Conf.ofFamilyRefl F n).pts := by
  rw [Conf.mem_pts_ofFamilyRefl] at ha ⊢
  rcases ha with h | h | h
  · exact Or.inr (Or.inl (by rwa [neg_neg]))
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨by rw [h.1, neg_zero], h.2⟩)

/-- The pole slots of the datum of a reflected y-class bound the lattice sums of `pprof` over the two
positive classes `r` and `−r`. -/
theorem sum_pprof_le_poleOrder (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (r : ℤ) (I : Finset ℤ)
    (hI : ∀ j ∈ I, j ∈ (Conf.ofFamilyPos F n).cls p r ∨ j ∈ (Conf.ofFamilyPos F n).cls p (-r)) :
    ∑ j ∈ I, F.pprof ((j : ℚ) / n) ≤ (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).poleOrder := by
  classical
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : (0 : ℚ) < (p : ℚ) / n := by
    have : (0 : ℚ) < p := by exact_mod_cast hp
    positivity
  set x : ℚ := (p : ℚ) / n with hxdef
  obtain ⟨b, hb⟩ : ∃ b, b = rep F.reflection x ((r : ℚ) / n) := ⟨_, rfl⟩
  have hdat : F.datum n x ((r : ℚ) / n) = F.datumAt n x b := by
    rw [hb]; rfl
  rw [hdat, NodeFamily.poleOrder_datumAt F hx n b]
  have hinj : Function.Injective (fun j : ℤ => (j : ℚ) / n) := by
    intro j j' h
    have := (div_left_inj' hn'.ne').mp h
    exact_mod_cast this
  have h1 : ∑ j ∈ I, F.pprof ((j : ℚ) / n) =
      ∑ y ∈ I.image (fun j : ℤ => (j : ℚ) / n), F.pprof y := by
    rw [Finset.sum_image (fun a _ c _ h => hinj h)]
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => F.pprof_nonneg y)
  have hb' : b = rep true x ((r : ℚ) / n) := by rw [hb, hF]
  have hclsb : ∀ y : ℚ, y ∈ Cls F.reflection b x ↔
      (y ∈ Cls1 ((r : ℚ) / n) x ∨ y ∈ Cls1 (((-r : ℤ) : ℚ) / n) x) := by
    intro y
    have h1 : rep true x b = rep true x ((r : ℚ) / n) := by
      rw [hb']; exact rep_of_mem_Lab hx true (rep_mem_Lab hx true _)
    rw [hF, mem_Cls_iff hx true y b, h1, ← mem_Cls_iff hx true y ((r : ℚ) / n), Cls_true]
    have e : (((-r : ℤ) : ℚ) / n) = -((r : ℚ) / n) := by push_cast; ring
    rw [e]
    simp only [Set.mem_union]
  intro y hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  rcases hI j hj with hj | hj
  · obtain ⟨hsup, hcl⟩ := (lat_iff F hn hp r j).mp hj
    obtain ⟨w, hw, hw1, hw2⟩ := F.exists_window_of_mem_support hsup
    rw [NodeFamily.mem_classNodes]
    exact ⟨w, hw, (hclsb _).mpr (Or.inl hcl), hw1, hw2⟩
  · obtain ⟨hsup, hcl⟩ := (lat_iff F hn hp (-r) j).mp hj
    obtain ⟨w, hw, hw1, hw2⟩ := F.exists_window_of_mem_support hsup
    rw [NodeFamily.mem_classNodes]
    exact ⟨w, hw, (hclsb _).mpr (Or.inr hcl), hw1, hw2⟩

/-- A point of the x-class `r` of the reflected configuration lies in the positive class `r` (if `a > 0`) or
`−a` lies in the positive class `−r` (if `a < 0`), when `p ∤ r`. -/
lemma mem_cls_ofFamilyRefl_cases (F : NodeFamily) (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ}
    (hn : 0 < n) {r a : ℤ} (ha : a ∈ (Conf.ofFamilyRefl F n).cls p r) (ha0 : a ≠ 0) :
    (0 < a ∧ a ∈ (Conf.ofFamilyPos F n).cls p r) ∨
      (a < 0 ∧ -a ∈ (Conf.ofFamilyPos F n).cls p (-r)) := by
  obtain ⟨hapts, hmod⟩ := Conf.mem_cls.mp ha
  rcases (Conf.mem_pts_ofFamilyRefl F n a).mp hapts with h1 | h1 | h1
  · exact Or.inl ⟨ofFamilyPos_pos F hpos hn h1, Conf.mem_cls.mpr ⟨h1, hmod⟩⟩
  · exact Or.inr ⟨by have := ofFamilyPos_pos F hpos hn h1; omega,
      Conf.mem_cls.mpr ⟨h1, (emod_neg_iff p a (-r)).mpr (by rw [neg_neg]; exact hmod)⟩⟩
  · exact absurd h1.1 ha0

/-- **The class rank is at most the pole slots of the datum** (the analogue of `rank_le_dim` for a
reflected family): `D_r = Σ_{a ∈ cls p r} poleOrd a ≤ δ(C).dim` for the x-class `r`, `p ∤ 2r`. -/
theorem rank_le_dim_refl (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ)
    (hr : ¬ (p : ℤ) ∣ 2 * r) :
    ∑ a ∈ (Conf.ofFamilyRefl F n).cls p r, (Conf.ofFamilyRefl F n).poleOrd a ≤
      (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).dim := by
  classical
  have hr' : ¬ (p : ℤ) ∣ r := fun h => hr (dvd_mul_of_dvd_right h 2)
  have ha0 : ∀ a ∈ (Conf.ofFamilyRefl F n).cls p r, a ≠ 0 := by
    intro a ha h0
    apply hr'
    have := (Conf.mem_cls.mp ha).2
    rw [h0, Int.zero_emod, eq_comm, ← Int.dvd_iff_emod_eq_zero] at this
    exact this
  have hstep : ∀ a ∈ (Conf.ofFamilyRefl F n).cls p r, (Conf.ofFamilyRefl F n).poleOrd a ≤
      (F.pprof (((|a| : ℤ) : ℚ) / n)).toNat := by
    intro a ha
    have h0 := toNat_neg_profile_le F (((|a| : ℤ) : ℚ) / n)
    have h1 := F.pprof_nonneg (((|a| : ℤ) : ℚ) / n)
    unfold Conf.poleOrd
    rw [Conf.ord_ofFamilyRefl_of_ne F n (ha0 a ha)]
    omega
  have hinjOn : Set.InjOn (fun a : ℤ => |a|) ((Conf.ofFamilyRefl F n).cls p r : Set ℤ) := by
    intro a ha b hb hab
    have hab' : |a| = |b| := hab
    rcases abs_eq_abs.mp hab' with h | h
    · exact h
    · exfalso
      apply hr
      have h3 : a % (p : ℤ) = r % (p : ℤ) := (Conf.mem_cls.mp ha).2
      have h4 : b % (p : ℤ) = r % (p : ℤ) := (Conf.mem_cls.mp hb).2
      rw [h] at h3
      have h5 : b % (p : ℤ) = (-r) % (p : ℤ) := (emod_neg_iff p b r).mp h3
      have h6 : r % (p : ℤ) = (-r) % (p : ℤ) := h4.symm.trans h5
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero] at h6
      have : r - -r = 2 * r := by ring
      rwa [this] at h6
  have h1 : ∑ a ∈ (Conf.ofFamilyRefl F n).cls p r, (Conf.ofFamilyRefl F n).poleOrd a ≤
      ∑ a ∈ (Conf.ofFamilyRefl F n).cls p r, (F.pprof (((|a| : ℤ) : ℚ) / n)).toNat :=
    Finset.sum_le_sum hstep
  have h2 : ∑ a ∈ (Conf.ofFamilyRefl F n).cls p r, (F.pprof (((|a| : ℤ) : ℚ) / n)).toNat =
      ∑ j ∈ ((Conf.ofFamilyRefl F n).cls p r).image (fun a : ℤ => |a|),
        (F.pprof ((j : ℚ) / n)).toNat := by
    rw [Finset.sum_image hinjOn]
  have h3 : (((∑ j ∈ ((Conf.ofFamilyRefl F n).cls p r).image (fun a : ℤ => |a|),
        (F.pprof ((j : ℚ) / n)).toNat : ℕ)) : ℤ) =
      ∑ j ∈ ((Conf.ofFamilyRefl F n).cls p r).image (fun a : ℤ => |a|), F.pprof ((j : ℚ) / n) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Int.toNat_of_nonneg (F.pprof_nonneg _)
  have h4 := sum_pprof_le_poleOrder F hF hn hp r
    (((Conf.ofFamilyRefl F n).cls p r).image (fun a : ℤ => |a|)) (by
      intro j hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
      rcases mem_cls_ofFamilyRefl_cases F hpos hn ha (ha0 a ha) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1]
        exact Or.inl h2
      · rw [abs_of_neg h1]
        exact Or.inr h2)
  unfold NodeDatum.dim
  omega

/-- The ramified class: the positive points of the x-class `0` have orders bounded by the pole slots of
the datum of the class `0`. -/
theorem rank_ram_pos_le_dim (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    ∑ a ∈ ((Conf.ofFamilyRefl F n).cls p 0).filter (fun a => 0 < a),
        (Conf.ofFamilyRefl F n).poleOrd a ≤ (F.datum n ((p : ℚ) / n) 0).dim := by
  classical
  have hstep : ∀ a ∈ ((Conf.ofFamilyRefl F n).cls p 0).filter (fun a => 0 < a),
      (Conf.ofFamilyRefl F n).poleOrd a ≤ (F.pprof ((a : ℚ) / n)).toNat := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    have h0 := toNat_neg_profile_le F ((a : ℚ) / n)
    have h1 := F.pprof_nonneg ((a : ℚ) / n)
    unfold Conf.poleOrd
    rw [Conf.ord_ofFamilyRefl_of_ne F n ha2.ne', abs_of_pos ha2]
    omega
  have hmem : ∀ a ∈ ((Conf.ofFamilyRefl F n).cls p 0).filter (fun a => 0 < a),
      a ∈ (Conf.ofFamilyPos F n).cls p 0 := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    rcases mem_cls_ofFamilyRefl_cases F hpos hn ha1 ha2.ne' with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd ha2 (by omega)
  have h1 := Finset.sum_le_sum hstep
  have h3 : (((∑ a ∈ ((Conf.ofFamilyRefl F n).cls p 0).filter (fun a => 0 < a),
        (F.pprof ((a : ℚ) / n)).toNat : ℕ)) : ℤ) =
      ∑ a ∈ ((Conf.ofFamilyRefl F n).cls p 0).filter (fun a => 0 < a), F.pprof ((a : ℚ) / n) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Int.toNat_of_nonneg (F.pprof_nonneg _)
  have h4 := sum_pprof_le_poleOrder F hF hn hp 0
    (((Conf.ofFamilyRefl F n).cls p 0).filter (fun a => 0 < a)) (fun j hj => Or.inl (hmem j hj))
  simp only [Int.cast_zero, zero_div] at h4
  unfold NodeDatum.dim
  omega

/-- The rank bound of the ramified class `0` in terms of the datum: `⌈|ε₀|/2⌉` (the even jets at the centre,
`poleOrd 0 = |ε₀|`) plus the pole slots of the class nodes `kp/n`, `k ≥ 1`. -/
def NodeFamily.ramDim (F : NodeFamily) (n p : ℕ) : ℕ :=
  ((Conf.ofFamilyRefl F n).poleOrd 0 + 1) / 2 + (F.datum n ((p : ℚ) / n) 0).dim

end Datum

/-! ### The minors of the reflected class matrices vanish above the rank -/

section Minors

variable {K : Type*} [Field K]

lemma ofFamilyRefl_hpts (F : NodeFamily) (n : ℕ) :
    ∀ a ∈ (Conf.ofFamilyRefl F n).pts, -a ∈ (Conf.ofFamilyRefl F n).pts :=
  fun _ ha => ofFamilyRefl_pts_neg F n ha

/-- **The rank bound (a), generic reflected y-class**: every minor of `reflMat` of size `> D_r`, the class
rank of the x-class `r`, vanishes. -/
theorem reflMat_minor_eq_zero_conf (F : NodeFamily) {n p : ℕ} (r : ℤ) (Ω : ℤ → ℕ → K) {h j : ℕ}
    (hj : ∑ a ∈ (Conf.ofFamilyRefl F n).cls p r, (Conf.ofFamilyRefl F n).poleOrd a < j)
    (f g : Fin j → Fin h) : ((F.reflMat n p r Ω h).submatrix f g).det = 0 := by
  have hq : F.reflMat n p r Ω h =
      gramG (classFormG (Conf.ofFamilyRefl F n) F.J Ω (F.coefZ n K) p r +
        classFormG (Conf.ofFamilyRefl F n) F.J Ω (F.coefZ n K) p (-r))
        (prodFam (fun r : Fin h => polyGerms (expand K 2 ((X : K[X]) ^ (r : ℕ))))
          (fun s : Fin h => polyGerms (expand K 2 ((X : K[X]) ^ (s : ℕ))))) := by
    unfold NodeFamily.reflMat
    rw [qFam_eq_prodFam]
  rw [hq]
  exact reflGram_det_eq_zero (conf := Conf.ofFamilyRefl F n) (ofFamilyRefl_hpts F n)
    (Conf.ofFamilyRefl_ord_neg F n) F.J Ω (F.coefZ n K) p r
    (fun r : Fin h => polyGerms (expand K 2 ((X : K[X]) ^ (r : ℕ))))
    (fun s : Fin h => polyGerms (expand K 2 ((X : K[X]) ^ (s : ℕ))))
    (fun s a k => germ_symm_expand ((X : K[X]) ^ (s : ℕ)) a k) hj f g

/-- **The rank bound (a), generic reflected y-class, against the datum**: minors of size `> δ(C).dim`
vanish. -/
theorem reflMat_minor_eq_zero (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ)
    (hr : ¬ (p : ℤ) ∣ 2 * r) (Ω : ℤ → ℕ → K) {h j : ℕ}
    (hj : (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).dim < j) (f g : Fin j → Fin h) :
    ((F.reflMat n p r Ω h).submatrix f g).det = 0 :=
  reflMat_minor_eq_zero_conf F r Ω (lt_of_le_of_lt (rank_le_dim_refl F hF hpos hn hp r hr) hj) f g

/-- **The rank bound (a), ramified class `0`**: every minor of `reflMatRam` of size
`> ⌈poleOrd 0 / 2⌉ + Σ_{a > 0} poleOrd a` vanishes. -/
theorem reflMatRam_minor_eq_zero_conf (F : NodeFamily) {n p : ℕ} (Ω : ℤ → ℕ → K) {h j : ℕ}
    (hj : ((Conf.ofFamilyRefl F n).poleOrd 0 + 1) / 2 +
      ∑ a ∈ ((Conf.ofFamilyRefl F n).cls p 0).filter (fun a => 0 < a),
        (Conf.ofFamilyRefl F n).poleOrd a < j)
    (f g : Fin j → Fin h) : ((F.reflMatRam n p Ω h).submatrix f g).det = 0 := by
  have hq : F.reflMatRam n p Ω h =
      gramG (classFormG (Conf.ofFamilyRefl F n) F.J Ω (F.coefZ n K) p 0)
        (prodFam (fun r : Fin h => polyGerms (expand K 2 ((X : K[X]) ^ (r : ℕ))))
          (fun s : Fin h => polyGerms (expand K 2 ((X : K[X]) ^ (s : ℕ))))) := by
    unfold NodeFamily.reflMatRam
    rw [qFam_eq_prodFam]
  rw [hq]
  exact reflRamGram_det_eq_zero (conf := Conf.ofFamilyRefl F n) (ofFamilyRefl_hpts F n)
    (Conf.ofFamilyRefl_ord_neg F n) F.J Ω (F.coefZ n K) p
    (fun r : Fin h => polyGerms (expand K 2 ((X : K[X]) ^ (r : ℕ))))
    (fun s : Fin h => polyGerms (expand K 2 ((X : K[X]) ^ (s : ℕ))))
    (fun s a k => germ_symm_expand ((X : K[X]) ^ (s : ℕ)) a k)
    (fun s k hk => germ_odd_expand ((X : K[X]) ^ (s : ℕ)) k hk) hj f g

/-- **The rank bound (a), ramified class `0`, against the datum**: minors of size `> ramDim` vanish. -/
theorem reflMatRam_minor_eq_zero (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (Ω : ℤ → ℕ → K)
    {h j : ℕ} (hj : F.ramDim n p < j) (f g : Fin j → Fin h) :
    ((F.reflMatRam n p Ω h).submatrix f g).det = 0 := by
  refine reflMatRam_minor_eq_zero_conf F Ω ?_ f g
  have := rank_ram_pos_le_dim F hF hpos hn hp
  unfold NodeFamily.ramDim at hj
  omega

end Minors

/-! ### Row L1 on a reflected family with the rank truncation -/

section L1

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- **The truncated rung relation of a generic reflected y-class**, with any bound `M` of the class rank:
the first `min h M` rungs `e + 2i`, `e = netOrder δ(C) − J`. -/
theorem reflMat_minorRel_len (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ)
    (hr : ¬ (p : ℤ) ∣ 2 * r) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hB : Bulk v (Conf.ofFamilyRefl F n) p r) (hB' : Bulk v (Conf.ofFamilyRefl F n) p (-r))
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) (M : ℕ)
    (hM : ∑ a ∈ (Conf.ofFamilyRefl F n).cls p r, (Conf.ofFamilyRefl F n).poleOrd a ≤ M) :
    MinorRel v (fun i : Fin (min h M) =>
      ((F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).netOrder - F.J) + 2 * ((i : ℕ) : ℤ))
      (F.reflMat n p r Ω h) := by
  have hsym : (Conf.ofFamilyRefl F n).netC p r = (Conf.ofFamilyRefl F n).netC p (-r) := by
    rw [netC_ofFamilyRefl_eq F hpos hn r, netC_ofFamilyRefl_eq F hpos hn (-r)]
    simp only [neg_neg, dvd_neg]
    ring
  have hrel := reflHankel_minorRel (J := F.J) hB hB' hsym hΩ hc h
  rw [netC_ofFamilyRefl F hF hpos hn hp r hr] at hrel
  refine MinorRel.trunc_fin (H := F.reflMat n p r Ω h) (min_le_left h M)
    (fun i : ℕ => ((F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).netOrder - F.J) + 2 * (i : ℤ))
    (mono_aff _ 2 (by norm_num)) hrel ?_
  intro j hj f g
  by_cases hjh : h < j
  · exact det_zero_of_card_lt (v := v) hjh _ f g
  · exact reflMat_minor_eq_zero_conf F r Ω (by omega) f g

/-- **Row L1 on a generic reflected y-class, with the rank truncation** ([F1] Thm 3.1 (1)–(3), (5), A5).
The rung list is `e + 2i`, `i < min h δ(C).dim`, `e = netOrder δ(C) − J`.  It implies `ur_L1_refl` (the
list `i < h`: `ur_L1_refl_of_trunc`). -/
theorem ur_L1_refl_trunc (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ)
    (hr : ¬ (p : ℤ) ∣ 2 * r) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hB : Bulk v (Conf.ofFamilyRefl F n) p r) (hB' : Bulk v (Conf.ofFamilyRefl F n) p (-r))
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (lin ((F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).netOrder - F.J)
        (min h (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).dim)) (F.reflMat n p r Ω h) :=
  rungRel_lin _ _ (reflMat_minorRel_len F hF hpos hn hp r hr Ω h hB hB' hΩ hc _
    (rank_le_dim_refl F hF hpos hn hp r hr))

/-- The same with the sharper bound `D_r = Σ_{a ∈ cls p r} poleOrd a` (the poles of the x-class itself,
not the pole slots of the datum). -/
theorem ur_L1_refl_rank (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ)
    (hr : ¬ (p : ℤ) ∣ 2 * r) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hB : Bulk v (Conf.ofFamilyRefl F n) p r) (hB' : Bulk v (Conf.ofFamilyRefl F n) p (-r))
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (lin ((F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).netOrder - F.J)
        (min h (∑ a ∈ (Conf.ofFamilyRefl F n).cls p r, (Conf.ofFamilyRefl F n).poleOrd a)))
      (F.reflMat n p r Ω h) :=
  rungRel_lin _ _ (reflMat_minorRel_len F hF hpos hn hp r hr Ω h hB hB' hΩ hc _ le_rfl)

/-- The truncated statement implies the untruncated one (`ur_L1_refl`): the list of `h` rungs. -/
theorem ur_L1_refl_of_trunc (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ)
    (hr : ¬ (p : ℤ) ∣ 2 * r) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hB : Bulk v (Conf.ofFamilyRefl F n) p r) (hB' : Bulk v (Conf.ofFamilyRefl F n) p (-r))
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (lin ((F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).netOrder - F.J) h)
      (F.reflMat n p r Ω h) :=
  rungRel_lin _ _ (MinorRel.mono_fin (min_le_left h _)
    (fun i : ℕ => ((F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).netOrder - F.J) + 2 * (i : ℤ))
    (reflMat_minorRel_len F hF hpos hn hp r hr Ω h hB hB' hΩ hc _
      (rank_le_dim_refl F hF hpos hn hp r hr)))

/-- **The truncated rung relation of the ramified class `0`**, with any bound `M` of its class rank: the
first `min h M` rungs `e₀ + 4i`, `e₀ = n₀ − J`. -/
theorem reflMatRam_minorRel_len (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hB : Bulk v (Conf.ofFamilyRefl F n) p 0) (hΩ : ∀ a s, 0 ≤ v (Ω a s))
    (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) (M : ℕ)
    (hM : ((Conf.ofFamilyRefl F n).poleOrd 0 + 1) / 2 +
      ∑ a ∈ ((Conf.ofFamilyRefl F n).cls p 0).filter (fun a => 0 < a),
        (Conf.ofFamilyRefl F n).poleOrd a ≤ M) :
    MinorRel v (fun i : Fin (min h M) => (F.n0 n p - F.J) + 4 * ((i : ℕ) : ℤ))
      (F.reflMatRam n p Ω h) := by
  have hrel := reflRamified_minorRel (J := F.J) hB hΩ hc h
  have e : (fun i : Fin h => (Conf.ofFamilyRefl F n).netC p 0 - F.J + 2 * ((i : ℕ) : ℤ) +
      2 * ((i : ℕ) : ℤ)) = fun i : Fin h => (F.n0 n p - F.J) + 4 * ((i : ℕ) : ℤ) := by
    funext i
    rw [netC_ofFamilyRefl_ram F hF hpos hn hp]
    ring
  rw [e] at hrel
  refine MinorRel.trunc_fin (H := F.reflMatRam n p Ω h) (min_le_left h M)
    (fun i : ℕ => (F.n0 n p - F.J) + 4 * (i : ℤ)) (mono_aff _ 4 (by norm_num)) hrel ?_
  intro j hj f g
  by_cases hjh : h < j
  · exact det_zero_of_card_lt (v := v) hjh _ f g
  · exact reflMatRam_minor_eq_zero_conf F Ω (by omega) f g

/-- **Row L1 at the ramified class `0`, with the rank truncation** ([F1] Thm 3.1 (5), (7), A5): the rung
list `e₀ + 4i`, `i < min h ramDim`, `e₀ = n₀ − J`, `n₀ = ε₀ + 2 Σ_{k≥1} ord(kp)`, and
`ramDim = ⌈|ε₀|/2⌉ + (pole slots of the nodes kp/n)`.  It implies `ur_L1_ramified`. -/
theorem ur_L1_ramified_trunc (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hB : Bulk v (Conf.ofFamilyRefl F n) p 0) (hΩ : ∀ a s, 0 ≤ v (Ω a s))
    (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (lin4 (F.n0 n p - F.J) (min h (F.ramDim n p))) (F.reflMatRam n p Ω h) :=
  rungRel_lin4 _ _ (reflMatRam_minorRel_len F hF hpos hn hp Ω h hB hΩ hc (F.ramDim n p) (by
    have := rank_ram_pos_le_dim F hF hpos hn hp
    unfold NodeFamily.ramDim
    omega))

/-- The same with the sharper bound `⌈poleOrd 0 / 2⌉ + Σ_{a>0} poleOrd a` (poles of the x-class itself). -/
theorem ur_L1_ramified_rank (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hB : Bulk v (Conf.ofFamilyRefl F n) p 0) (hΩ : ∀ a s, 0 ≤ v (Ω a s))
    (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (lin4 (F.n0 n p - F.J) (min h (((Conf.ofFamilyRefl F n).poleOrd 0 + 1) / 2 +
      ∑ a ∈ ((Conf.ofFamilyRefl F n).cls p 0).filter (fun a => 0 < a),
        (Conf.ofFamilyRefl F n).poleOrd a))) (F.reflMatRam n p Ω h) :=
  rungRel_lin4 _ _ (reflMatRam_minorRel_len F hF hpos hn hp Ω h hB hΩ hc _ le_rfl)

/-- The truncated ramified statement implies the untruncated one (`ur_L1_ramified`). -/
theorem ur_L1_ramified_of_trunc (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hB : Bulk v (Conf.ofFamilyRefl F n) p 0) (hΩ : ∀ a s, 0 ≤ v (Ω a s))
    (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (lin4 (F.n0 n p - F.J) h) (F.reflMatRam n p Ω h) :=
  rungRel_lin4 _ _ (MinorRel.mono_fin (min_le_left h _)
    (fun i : ℕ => (F.n0 n p - F.J) + 4 * (i : ℤ))
    (reflMatRam_minorRel_len F hF hpos hn hp Ω h hB hΩ hc (F.ramDim n p) (by
      have := rank_ram_pos_le_dim F hF hpos hn hp
      unfold NodeFamily.ramDim
      omega)))

end L1

end

end CatalanCore.Uniform.Content.Generic.UR
