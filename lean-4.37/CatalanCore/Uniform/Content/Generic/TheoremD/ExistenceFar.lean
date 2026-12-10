module

public import CatalanCore.Uniform.Content.Generic.TheoremD.ExistenceL1

@[expose] public section

/-!
# Theorem D existence: continuity of `Λ'` on the far factor (`cont_far`)

`Level1Fun.cont_far` ([DNJ] (1.2)): for `S` with poles only at the near set and `U` a far factor,
`Λ'(D^J(S Y^m U(pY))) = lim_N Σ_{l<N} υ_l p^l Λ'(D^J(S Y^{m+l}))`. The proof bounds `Λ'` on `W · G`, for
`W` with poles in the near set and `G` an integral polynomial, by a finite combination of `1` and the
constants `Z`, with coefficients bounded uniformly in `G` (`toLin_mul_int`), then uses that the tail of the
far factor is `p^N` times an integral polynomial over a fixed unit-denominator function (`far_tail`).
-/

open Polynomial
namespace CatalanCore.Uniform.Content.Generic.TheoremD.Existence
section IntPoly
variable {p : ℕ} [hp : Fact p.Prime]

example (y : ℤ_[p]) : algebraMap ℤ_[p] ℚ_[p] y = (y : ℚ_[p]) := rfl

lemma norm_algebraMap_int (z : ℤ_[p]) : ‖algebraMap ℤ_[p] ℚ_[p] z‖ ≤ 1 := by
  have := z.norm_le_one
  rw [PadicInt.norm_def] at this
  exact this

lemma norm_eval_int (P0 : ℤ_[p][X]) (y : ℤ_[p]) :
    ‖(P0.map (algebraMap ℤ_[p] ℚ_[p])).eval (y : ℚ_[p])‖ ≤ 1 := by
  have h : (P0.map (algebraMap ℤ_[p] ℚ_[p])).eval (algebraMap ℤ_[p] ℚ_[p] y) =
      algebraMap ℤ_[p] ℚ_[p] (P0.eval y) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have h2 : (y : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] y := rfl
  rw [h2, h]
  exact norm_algebraMap_int _

lemma pow_mul_pp (a : ℚ_[p]) (r j : ℕ) (hr : r ≤ j) :
    (RatFunc.X - RatFunc.C a : RatFunc ℚ_[p]) ^ r * pp a j = pp a (j - r) := by
  have hu := XsubC_ne (K := ℚ_[p]) a
  unfold pp
  have : j + 1 = r + (j - r + 1) := by omega
  rw [this, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu), one_mul]
lemma pp_mul_int (a : ℤ_[p]) (j : ℕ) (G0 : ℤ_[p][X]) :
    ∃ (t : ℕ → ℤ_[p]) (Δ : ℤ_[p][X]),
      algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (G0.map (algebraMap ℤ_[p] ℚ_[p])) * pp (a : ℚ_[p]) j =
        ∑ r ∈ Finset.range (j + 1), ((t r : ℤ_[p]) : ℚ_[p]) • pp (a : ℚ_[p]) r +
          algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Δ.map (algebraMap ℤ_[p] ℚ_[p])) := by
  have hM : ((X - Polynomial.C a) ^ (j + 1) : ℤ_[p][X]).Monic := (monic_X_sub_C a).pow _
  set M : ℤ_[p][X] := (X - Polynomial.C a) ^ (j + 1) with hMdef
  have hMd : M.natDegree = j + 1 := by
    rw [hMdef, (monic_X_sub_C a).natDegree_pow, natDegree_X_sub_C]; ring
  have hM1 : M ≠ 1 := by
    intro h; rw [h, natDegree_one] at hMd; omega
  set T := G0 %ₘ M with hT
  set Δ := G0 /ₘ M with hΔ
  have hG : G0 = T + M * Δ := (modByMonic_add_div G0 M).symm
  have hdeg : T.natDegree < j + 1 := by
    have h := natDegree_modByMonic_lt G0 hM hM1
    rw [hMd] at h
    exact h
  have hTs : T = ∑ r ∈ Finset.range (j + 1), Polynomial.C ((taylor a T).coeff r) *
      (X - Polynomial.C a) ^ r := by
    conv_lhs => rw [← sum_taylor_eq T a]
    rw [Polynomial.sum_over_range' _ (fun n => by simp) (j + 1) (by rwa [natDegree_taylor])]
  refine ⟨fun r => (taylor a T).coeff (j - r), Δ, ?_⟩
  have hu := XsubC_ne (K := ℚ_[p]) (a : ℚ_[p])
  have hMr : algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (M.map (algebraMap ℤ_[p] ℚ_[p])) =
      (RatFunc.X - RatFunc.C (a : ℚ_[p])) ^ (j + 1) := by
    rw [hMdef]
    simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_pow, map_sub,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rfl
  have h1 : algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (G0.map (algebraMap ℤ_[p] ℚ_[p])) =
      algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (T.map (algebraMap ℤ_[p] ℚ_[p])) +
        (RatFunc.X - RatFunc.C (a : ℚ_[p])) ^ (j + 1) *
          algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Δ.map (algebraMap ℤ_[p] ℚ_[p])) := by
    conv_lhs => rw [hG]
    rw [Polynomial.map_add, Polynomial.map_mul, map_add, map_mul, hMr]
  have h2 : (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (T.map (algebraMap ℤ_[p] ℚ_[p]))) * pp (a : ℚ_[p]) j =
      ∑ r ∈ Finset.range (j + 1), (((taylor a T).coeff (j - r) : ℤ_[p]) : ℚ_[p]) • pp (a : ℚ_[p]) r := by
    conv_lhs => rw [hTs]
    rw [Polynomial.map_sum, map_sum, Finset.sum_mul, ← Finset.sum_range_reflect _ (j + 1)]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hr' : r < j + 1 := Finset.mem_range.1 hr
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, map_mul, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    have hc : (algebraMap ℤ_[p] ℚ_[p]) a = (a : ℚ_[p]) := rfl
    have e : j + 1 - 1 - r = j - r := by omega
    rw [hc, e, mul_assoc, pow_mul_pp _ (j - r) j (by omega), RatFunc.smul_eq_C_mul]
    have e2 : j - (j - r) = r := by omega
    rw [e2]
    rfl
  rw [h1, add_mul, h2]
  congr 1
  unfold pp
  field_simp


end IntPoly

section Bounded
variable {p : ℕ} [hp : Fact p.Prime]
variable {v : ℤ_[p]} {hv : IsUnit (1 - v)} {Sigma : Finset ℤ_[p]} {V : Type*} [AddCommGroup V]
  [Module ℚ_[p] V] {Z : ℤ_[p] → ℕ → V} {vone : V}

/-- `x` is a combination `a₀ · 1 + Σ_{a ∈ -Σ} Σ_{r<N} b_{a,r} Z(-a, r)` with all coefficients of norm `≤ C`. -/
def BC (Sigma : Finset ℤ_[p]) (Z : ℤ_[p] → ℕ → V) (vone : V) (C : ℝ) (N : ℕ) (x : V) : Prop :=
  ∃ (a0 : ℚ_[p]) (b : ℤ_[p] → ℕ → ℚ_[p]), ‖a0‖ ≤ C ∧ (∀ a r, ‖b a r‖ ≤ C) ∧
    x = a0 • vone + ∑ a ∈ polePos Sigma, ∑ r ∈ Finset.range N, b a r • Z (-a) r

lemma BC.zero {C : ℝ} (hC : 0 ≤ C) (N : ℕ) : BC Sigma Z vone C N 0 :=
  ⟨0, fun _ _ => 0, by simpa using hC, fun _ _ => by simpa using hC, by simp⟩

lemma BC.add {C : ℝ} {N : ℕ} {x y : V} (hx : BC Sigma Z vone C N x) (hy : BC Sigma Z vone C N y) :
    BC Sigma Z vone C N (x + y) := by
  obtain ⟨a0, b, ha, hb, rfl⟩ := hx
  obtain ⟨a1, c, ha1, hc, rfl⟩ := hy
  refine ⟨a0 + a1, fun a r => b a r + c a r, ?_, fun a r => ?_, ?_⟩
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha ha1)
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hb a r) (hc a r))
  · simp only [add_smul, Finset.sum_add_distrib]
    abel

lemma BC.smul {C K : ℝ} {N : ℕ} {x : V} (w : ℚ_[p]) (hw : ‖w‖ ≤ K) (hx : BC Sigma Z vone C N x) :
    BC Sigma Z vone (K * C) N (w • x) := by
  obtain ⟨a0, b, ha, hb, rfl⟩ := hx
  refine ⟨w * a0, fun a r => w * b a r, ?_, fun a r => ?_, ?_⟩
  · rw [norm_mul]; exact mul_le_mul hw ha (norm_nonneg _) ((norm_nonneg _).trans hw)
  · rw [norm_mul]; exact mul_le_mul hw (hb a r) (norm_nonneg _) ((norm_nonneg _).trans hw)
  · rw [smul_add, smul_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => smul_smul _ _ _

lemma BC.mono {C C' : ℝ} (h : C ≤ C') {N : ℕ} {x : V} (hx : BC Sigma Z vone C N x) :
    BC Sigma Z vone C' N x := by
  obtain ⟨a0, b, ha, hb, e⟩ := hx
  exact ⟨a0, b, ha.trans h, fun a r => (hb a r).trans h, e⟩

lemma BC.sum {C : ℝ} {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → V)
    (hC : 0 ≤ C) (h : ∀ i ∈ s, BC Sigma Z vone C N (f i)) : BC Sigma Z vone C N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BC.zero hC N
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma BC.vone_smul {C : ℝ} (hC : 0 ≤ C) (N : ℕ) (c : ℚ_[p]) (hc : ‖c‖ ≤ C) :
    BC Sigma Z vone C N (c • vone) :=
  ⟨c, fun _ _ => 0, hc, fun _ _ => by simpa using hC, by simp⟩

lemma BC.pole_sum {C : ℝ} (hC : 0 ≤ C) {N M : ℕ} (hM : M ≤ N) {a : ℤ_[p]} (ha : a ∈ polePos Sigma)
    (c : ℕ → ℚ_[p]) (hc : ∀ r, ‖c r‖ ≤ C) :
    BC Sigma Z vone C N (∑ r ∈ Finset.range M, c r • Z (-a) r) := by
  classical
  refine ⟨0, fun a' r => if a' = a ∧ r < M then c r else 0, by simpa using hC, fun a' r => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hc r
    · simpa using hC
  · rw [zero_smul, zero_add, Finset.sum_eq_single a (fun b _ hb => by simp [hb])
      (fun h => absurd ha h)]
    simp only [true_and]
    have h1 : ∀ r ∈ Finset.range N, (if r < M then c r else 0) • Z (-a) r =
        (if r < M then c r • Z (-a) r else 0) := by
      intro r _; split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun r => by simp; omega) (fun _ _ => rfl) |>.symm

section Level1Far
variable (L : Level1Fun p v hv Sigma V Z vone)

lemma toLin_pp_pos {a : ℤ_[p]} (ha : a ∈ polePos Sigma) (r : ℕ) :
    L.toLin (pp (a : ℚ_[p]) r) = Z (-a) r := by
  have := L.on_pp (-a) (mem_polePos.1 ha) r
  simpa using this

lemma toLin_alg_int (Δ : ℤ_[p][X]) :
    ∃ c : ℚ_[p], ‖c‖ ≤ 1 ∧
      L.toLin (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Δ.map (algebraMap ℤ_[p] ℚ_[p]))) = c • vone := by
  have hf : algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Δ.map (algebraMap ℤ_[p] ℚ_[p])) ∈ RegZ p :=
    fun x => regAt_algebraMap_poly _ _
  refine ⟨muReg v hv ⟨_, hf⟩, muReg_norm_le v hv _ 1 zero_le_one (fun x => ?_), L.on_reg _ hf⟩
  show ‖RatFunc.eval (RingHom.id ℚ_[p]) (x : ℚ_[p]) _‖ ≤ 1
  rw [RatFunc.eval_algebraMap, Polynomial.eval₂_id]
  exact norm_eval_int Δ x

lemma toLin_reg_mul_int {Wr : RatFunc ℚ_[p]} (hWr : Wr ∈ RegZ p) (G0 : ℤ_[p][X]) :
    ∃ c : ℚ_[p], ‖c‖ ≤ ‖regFun Wr hWr‖ ∧
      L.toLin (Wr * algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (G0.map (algebraMap ℤ_[p] ℚ_[p]))) = c • vone := by
  have hG : algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (G0.map (algebraMap ℤ_[p] ℚ_[p])) ∈ RegZ p :=
    fun x => regAt_algebraMap_poly _ _
  have hf : Wr * algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (G0.map (algebraMap ℤ_[p] ℚ_[p])) ∈ RegZ p :=
    (RegZ p).mul_mem hWr hG
  refine ⟨muReg v hv ⟨_, hf⟩, muReg_norm_le v hv _ _ (norm_nonneg _) (fun x => ?_), L.on_reg _ hf⟩
  show ‖RatFunc.eval (RingHom.id ℚ_[p]) (x : ℚ_[p]) _‖ ≤ _
  have h1 := RatFunc.eval_mul (RingHom.id ℚ_[p]) (x : ℚ_[p]) (DenOK.eval₂ hWr x) (DenOK.eval₂ hG x)
  rw [h1, norm_mul]
  have h2 : ‖RatFunc.eval (RingHom.id ℚ_[p]) (x : ℚ_[p]) Wr‖ ≤ ‖regFun Wr hWr‖ := by
    rw [← regFun_apply Wr hWr x]
    exact ContinuousMap.norm_coe_le_norm _ x
  have h3 : ‖RatFunc.eval (RingHom.id ℚ_[p]) (x : ℚ_[p])
      (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (G0.map (algebraMap ℤ_[p] ℚ_[p])))‖ ≤ 1 := by
    rw [RatFunc.eval_algebraMap, Polynomial.eval₂_id]
    exact norm_eval_int G0 x
  calc _ ≤ ‖regFun Wr hWr‖ * 1 := mul_le_mul h2 h3 (norm_nonneg _) (norm_nonneg _)
    _ = _ := mul_one _

theorem toLin_mul_int {W : RatFunc ℚ_[p]} (hW : W ∈ DomS (polePos Sigma)) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ G0 : ℤ_[p][X],
      BC Sigma Z vone C N
        (L.toLin (W * algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (G0.map (algebraMap ℤ_[p] ℚ_[p])))) := by
  classical
  obtain ⟨N, hvan, hmem⟩ := decomp (polePos Sigma) W hW
  set Wr := W - sumPP (polePos Sigma) N W with hWr
  set K0 : ℝ := ∑ a ∈ polePos Sigma, ∑ j ∈ Finset.range N, ‖cc (a : ℚ_[p]) j W‖ with hK0
  have hK0nn : 0 ≤ K0 := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun j _ => norm_nonneg _))
  set C : ℝ := max ‖regFun Wr hmem‖ (K0 * 1) with hCdef
  have hC : 0 ≤ C := (norm_nonneg _).trans (le_max_left _ _)
  refine ⟨C, N, hC, fun G0 => ?_⟩
  set G := algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (G0.map (algebraMap ℤ_[p] ℚ_[p])) with hG
  have hdec : W * G = Wr * G + ∑ a ∈ polePos Sigma, ∑ j ∈ Finset.range N,
      cc (a : ℚ_[p]) j W • (pp (a : ℚ_[p]) j * G) := by
    have : W = Wr + sumPP (polePos Sigma) N W := by rw [hWr]; abel
    conv_lhs => rw [this]
    rw [add_mul]
    congr 1
    unfold sumPP
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by rw [smul_mul_assoc])
  rw [hdec, map_add, map_sum]
  refine BC.add ?_ ?_
  · obtain ⟨c, hc, he⟩ := toLin_reg_mul_int L hmem G0
    rw [he]
    exact BC.vone_smul hC N c (hc.trans (le_max_left _ _))
  · refine BC.sum _ _ hC (fun a ha => ?_)
    rw [map_sum]
    refine BC.sum _ _ hC (fun j hj => ?_)
    rw [map_smul]
    obtain ⟨t, Δ, h⟩ := pp_mul_int a j G0
    have hj' : j + 1 ≤ N := Finset.mem_range.1 hj
    obtain ⟨c, hc, he⟩ := toLin_alg_int L Δ
    have hpp : pp (a : ℚ_[p]) j * G = ∑ r ∈ Finset.range (j + 1), ((t r : ℤ_[p]) : ℚ_[p]) • pp (a : ℚ_[p]) r +
        algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Δ.map (algebraMap ℤ_[p] ℚ_[p])) := by
      rw [mul_comm]; exact h
    have hval : L.toLin (pp (a : ℚ_[p]) j * G) =
        ∑ r ∈ Finset.range (j + 1), ((t r : ℤ_[p]) : ℚ_[p]) • Z (-a) r + c • vone := by
      rw [hpp, map_add, map_sum, he]
      congr 1
      exact Finset.sum_congr rfl (fun r _ => by rw [map_smul, toLin_pp_pos L ha r])
    rw [hval]
    have hbase : BC Sigma Z vone 1 N (∑ r ∈ Finset.range (j + 1), ((t r : ℤ_[p]) : ℚ_[p]) • Z (-a) r +
        c • vone) :=
      BC.add (BC.pole_sum zero_le_one hj' ha _ (fun r => norm_algebraMap_int _))
        (BC.vone_smul zero_le_one N c hc)
    have hw : ‖cc (a : ℚ_[p]) j W‖ ≤ K0 := by
      have h1 : ‖cc (a : ℚ_[p]) j W‖ ≤ ∑ j' ∈ Finset.range N, ‖cc (a : ℚ_[p]) j' W‖ :=
        Finset.single_le_sum (f := fun j' => ‖cc (a : ℚ_[p]) j' W‖) (fun _ _ => norm_nonneg _) hj
      have h2 : ∑ j' ∈ Finset.range N, ‖cc (a : ℚ_[p]) j' W‖ ≤ K0 :=
        Finset.single_le_sum (f := fun a' : ℤ_[p] => ∑ j' ∈ Finset.range N, ‖cc (a' : ℚ_[p]) j' W‖)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) ha
      exact h1.trans h2
    exact (BC.smul _ hw hbase).mono (le_max_right _ _)


lemma tendsto_pow_mul {C : ℝ} (c : ℕ → ℚ_[p]) (h : ∀ n, ‖c n‖ ≤ C) :
    Filter.Tendsto (fun n => (p : ℚ_[p]) ^ n * c n) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have h0 : Filter.Tendsto (fun n : ℕ => C * ((p : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp1).const_mul C
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
  rw [norm_mul, norm_pow, Padic.norm_p, mul_comm]
  exact mul_le_mul_of_nonneg_right (h n) (by positivity)

theorem jet_tendsto_zero [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V]
    (J : ℕ) : ∀ {W : RatFunc ℚ_[p]}, W ∈ DomS (polePos Sigma) → ∀ (G0 : ℕ → ℤ_[p][X]),
      Filter.Tendsto (fun n => L.jet J (W * (RatFunc.C ((p : ℚ_[p]) ^ n) *
        algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) ((G0 n).map (algebraMap ℤ_[p] ℚ_[p]))))) Filter.atTop (nhds 0) := by
  induction J with
  | zero =>
    intro W hW G0
    obtain ⟨C, N, hC, hB⟩ := toLin_mul_int L hW
    have hB' := fun n => hB (G0 n)
    unfold BC at hB'
    choose a0 b ha hb he using hB'
    have key : ∀ n, L.jet 0 (W * (RatFunc.C ((p : ℚ_[p]) ^ n) *
        algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) ((G0 n).map (algebraMap ℤ_[p] ℚ_[p])))) =
        (((p : ℚ_[p]) ^ n * a0 n) • vone) + ∑ a ∈ polePos Sigma, ∑ r ∈ Finset.range N,
          (((p : ℚ_[p]) ^ n * b n a r) • Z (-a) r) := by
      intro n
      have eq : W * (RatFunc.C ((p : ℚ_[p]) ^ n) *
          algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) ((G0 n).map (algebraMap ℤ_[p] ℚ_[p]))) =
          ((p : ℚ_[p]) ^ n) • (W * algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) ((G0 n).map (algebraMap ℤ_[p] ℚ_[p]))) := by
        rw [RatFunc.smul_eq_C_mul]; ring
      rw [L.jet_apply, Function.iterate_zero, id, eq, map_smul, he n, smul_add, smul_smul, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl (fun r _ => by rw [smul_smul])
    simp only [key]
    have h1 := (tendsto_pow_mul (fun n => a0 n) ha).smul_const vone
    rw [zero_smul] at h1
    have h2 : Filter.Tendsto (fun n => ∑ a ∈ polePos Sigma, ∑ r ∈ Finset.range N,
        (((p : ℚ_[p]) ^ n * b n a r) • Z (-a) r)) Filter.atTop (nhds 0) := by
      have : (0 : V) = ∑ a ∈ polePos Sigma, ∑ r ∈ Finset.range N, (0 : V) := by simp
      rw [this]
      refine tendsto_finsetSum _ (fun a _ => tendsto_finsetSum _ (fun r _ => ?_))
      have := (tendsto_pow_mul (fun n => b n a r) (fun n => hb n a r)).smul_const (Z (-a) r)
      rwa [zero_smul] at this
    simpa using h1.add h2
  | succ J ih =>
    intro W hW G0
    have hW' : ratD W ∈ DomS (polePos Sigma) := DomS_ratD hW
    have e : ∀ n, L.jet (J + 1) (W * (RatFunc.C ((p : ℚ_[p]) ^ n) *
        algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) ((G0 n).map (algebraMap ℤ_[p] ℚ_[p])))) =
        L.jet J (ratD W * (RatFunc.C ((p : ℚ_[p]) ^ n) *
          algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) ((G0 n).map (algebraMap ℤ_[p] ℚ_[p])))) +
        L.jet J (W * (RatFunc.C ((p : ℚ_[p]) ^ n) *
          algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) ((derivative (G0 n)).map (algebraMap ℤ_[p] ℚ_[p])))) := by
      intro n
      rw [L.jet_apply, Function.iterate_succ_apply, ← L.jet_apply, ratD_mul, ratD_mul, ratD_C,
        ratD_algebraMap, Polynomial.derivative_map, ← map_add]
      congr 1
      ring
    simp only [e]
    simpa using (ih hW' G0).add (ih hW (fun n => derivative (G0 n)))

end Level1Far
end Bounded

section FarTail
variable {p : ℕ} [hp : Fact p.Prime]

lemma ps_map_coe (P : ℤ_[p][X]) :
    PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (P : PowerSeries ℤ_[p]) =
      ((P.map (algebraMap ℤ_[p] ℚ_[p]) : ℚ_[p][X]) : PowerSeries ℚ_[p]) := by
  ext n; simp [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_map]

/-- the series `N/D` over `ℤ_p` (`D(0)` a unit). -/
noncomputable def farSeries (Nu Dn : ℤ_[p][X]) (hu : IsUnit (Dn.coeff 0)) : PowerSeries ℤ_[p] :=
  (Nu : PowerSeries ℤ_[p]) * PowerSeries.invOfUnit (Dn : PowerSeries ℤ_[p]) hu.unit

lemma farSeries_spec (Nu Dn : ℤ_[p][X]) (hu : IsUnit (Dn.coeff 0)) :
    (Dn : PowerSeries ℤ_[p]) * farSeries Nu Dn hu = (Nu : PowerSeries ℤ_[p]) := by
  unfold farSeries
  rw [mul_left_comm, PowerSeries.mul_invOfUnit _ _ (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hu.unit_spec]), mul_one]

lemma farFactor_expansion (Nu Dn : ℤ_[p][X]) (hu : IsUnit (Dn.coeff 0)) {U : RatFunc ℚ_[p]}
    (hUe : U = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Nu.map (algebraMap ℤ_[p] ℚ_[p])) /
      algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Dn.map (algebraMap ℤ_[p] ℚ_[p]))) :
    coeA U = ((PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (farSeries Nu Dn hu) : PowerSeries ℚ_[p]) :
      LaurentSeries ℚ_[p]) := by
  have hD0 : (Dn.map (algebraMap ℤ_[p] ℚ_[p])) ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff 0) h
    simp only [Polynomial.coeff_map, coeff_zero] at this
    exact hu.ne_zero ((map_eq_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).1 this)
  have hDa : algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Dn.map (algebraMap ℤ_[p] ℚ_[p])) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℚ_[p][X] (RatFunc ℚ_[p]))).2 hD0
  have h1 : U * algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Dn.map (algebraMap ℤ_[p] ℚ_[p])) =
      algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Nu.map (algebraMap ℤ_[p] ℚ_[p])) := by
    rw [hUe]; exact div_mul_cancel₀ _ hDa
  have h2 := congrArg coeA h1
  rw [map_mul, coeA_poly, coeA_poly] at h2
  have hDL : ((Dn.map (algebraMap ℤ_[p] ℚ_[p]) : ℚ_[p][X]) : PowerSeries ℚ_[p]) ≠ 0 := by
    intro h
    exact hD0 (Polynomial.coe_eq_zero_iff.1 h)
  have hDL' : (((Dn.map (algebraMap ℤ_[p] ℚ_[p]) : ℚ_[p][X]) : PowerSeries ℚ_[p]) : LaurentSeries ℚ_[p]) ≠ 0 := by
    intro h
    exact hDL (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by simpa using h))
  refine mul_right_cancel₀ hDL' ?_
  rw [h2, ← PowerSeries.coe_mul, ← ps_map_coe, ← ps_map_coe, ← map_mul, mul_comm, farSeries_spec, ps_map_coe]

lemma farCoeff_eq {U : RatFunc ℚ_[p]} (Nu Dn : ℤ_[p][X]) (hu : IsUnit (Dn.coeff 0))
    (hUe : U = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Nu.map (algebraMap ℤ_[p] ℚ_[p])) /
      algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Dn.map (algebraMap ℤ_[p] ℚ_[p]))) (l : ℕ) :
    (coeA U).coeff (l : ℤ) = algebraMap ℤ_[p] ℚ_[p] ((farSeries Nu Dn hu).coeff l) := by
  rw [farFactor_expansion Nu Dn hu hUe, PowerSeries.coeff_coe]
  simp [PowerSeries.coeff_map]

lemma farTrunc_dvd (Nu Dn : ℤ_[p][X]) (hu : IsUnit (Dn.coeff 0)) (N : ℕ) :
    (X : ℤ_[p][X]) ^ N ∣ Nu - Dn * PowerSeries.trunc N (farSeries Nu Dn hu) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub]
  have h := congrArg (fun q => q.coeff d)
    (PowerSeries.trunc_trunc_mul (n := N) (farSeries Nu Dn hu) (Dn : PowerSeries ℤ_[p]))
  simp only [PowerSeries.coeff_trunc, if_pos hd] at h
  have h1 : (Dn * PowerSeries.trunc N (farSeries Nu Dn hu)).coeff d =
      PowerSeries.coeff d ((PowerSeries.trunc N (farSeries Nu Dn hu) : PowerSeries ℤ_[p]) * (Dn : PowerSeries ℤ_[p])) := by
    rw [← Polynomial.coeff_coe, Polynomial.coe_mul, mul_comm]
  rw [h1, h, mul_comm, farSeries_spec, Polynomial.coeff_coe, sub_self]

lemma isUnit_eval_pmul (Dn : ℤ_[p][X]) (hu : IsUnit (Dn.coeff 0)) (x : ℤ_[p]) :
    IsUnit (Dn.eval ((p : ℤ_[p]) * x)) := by
  have h : Dn.eval ((p : ℤ_[p]) * x) = ((p : ℤ_[p]) * x) * (Dn.divX).eval ((p : ℤ_[p]) * x) + Dn.coeff 0 := by
    conv_lhs => rw [← divX_mul_X_add Dn]
    simp [eval_add, eval_mul, eval_C]
    ring
  rw [h, isUnit_iff_toZMod]
  rw [map_add, map_mul, map_mul]
  have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by
    have := map_natCast (PadicInt.toZMod (p := p)) p
    rw [this]; exact ZMod.natCast_self p
  rw [hp0, zero_mul, zero_mul, zero_add]
  exact (isUnit_iff_toZMod _).1 hu

lemma subAlg_alg (q : ℚ_[p][X]) :
    subAlg 0 (p : ℚ_[p]) (p_ne_zero' p) (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) q) =
      algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (q.comp (Polynomial.C (p : ℚ_[p]) * X)) := by
  rw [subAlg_algebraMap, Polynomial.comp_eq_aeval]
  simp

theorem far_tail {U : RatFunc ℚ_[p]} (hU : FarFactor U) :
    ∃ Wd : RatFunc ℚ_[p], Wd ∈ RegZ p ∧ ∀ N : ℕ, ∃ G0 : ℤ_[p][X],
      farSub p U - algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (∑ l ∈ Finset.range N,
          Polynomial.C (farCoeff U l * (p : ℚ_[p]) ^ l) * X ^ l) =
        RatFunc.C ((p : ℚ_[p]) ^ N) * Wd *
          algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (G0.map (algebraMap ℤ_[p] ℚ_[p])) := by
  obtain ⟨Nu, Dn, hu, hUe⟩ := hU
  set Dn' := Dn.map (algebraMap ℤ_[p] ℚ_[p]) with hDn'
  set Nu' := Nu.map (algebraMap ℤ_[p] ℚ_[p]) with hNu'
  set Dt : ℚ_[p][X] := Dn'.comp (Polynomial.C (p : ℚ_[p]) * X) with hDt
  have hDtne : ∀ x : ℤ_[p], Dt.eval (x : ℚ_[p]) ≠ 0 := by
    intro x
    have h1 : Dt.eval (x : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] (Dn.eval ((p : ℤ_[p]) * x)) := by
      rw [hDt, eval_comp, eval_mul, eval_C, eval_X, hDn', Polynomial.eval_map, ← Polynomial.eval₂_at_apply]
      congr 1
    rw [h1]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).2 (isUnit_eval_pmul Dn hu x).ne_zero
  refine ⟨(algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) Dt)⁻¹, fun x => regAt_inv_algebraMap _ (hDtne x), fun N => ?_⟩
  obtain ⟨Q, hQ⟩ := farTrunc_dvd Nu Dn hu N
  refine ⟨X ^ N * Q.comp (Polynomial.C (p : ℤ_[p]) * X), ?_⟩
  set tr := PowerSeries.trunc N (farSeries Nu Dn hu) with htr
  -- the truncated polynomial
  have hUN : ∑ l ∈ Finset.range N, Polynomial.C (farCoeff U l * (p : ℚ_[p]) ^ l) * (X : ℚ_[p][X]) ^ l =
      (tr.map (algebraMap ℤ_[p] ℚ_[p])).comp (Polynomial.C (p : ℚ_[p]) * X) := by
    ext n
    rw [comp_C_mul_X_coeff, Polynomial.coeff_map, htr, PowerSeries.coeff_trunc]
    simp only [Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    unfold farCoeff
    by_cases hn : n < N
    · rw [if_pos hn, if_pos hn, farCoeff_eq Nu Dn hu hUe n]
    · rw [if_neg hn, if_neg hn]; simp
  rw [hUN]
  have hid := congrArg (fun q => (q.map (algebraMap ℤ_[p] ℚ_[p])).comp (Polynomial.C (p : ℚ_[p]) * X)) hQ
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, sub_comp, mul_comp,
    pow_comp, X_comp] at hid
  have hE := congrArg (algebraMap ℚ_[p][X] (RatFunc ℚ_[p])) hid
  simp only [map_sub, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C] at hE
  unfold farSub
  rw [hUe, map_div₀, subAlg_alg, subAlg_alg]
  have hDtA : algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) Dt ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℚ_[p][X] (RatFunc ℚ_[p]))).2
      (fun h => hDtne 0 (by simp [h]))
  have hG : Polynomial.map (algebraMap ℤ_[p] ℚ_[p]) (X ^ N * Q.comp (Polynomial.C (p : ℤ_[p]) * X)) =
      X ^ N * (Q.map (algebraMap ℤ_[p] ℚ_[p])).comp (Polynomial.C (p : ℚ_[p]) * X) := by
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_comp, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X]
    rfl
  rw [hG]
  simp only [map_mul, map_pow, RatFunc.algebraMap_X]
  rw [← hDt]
  have hE' : algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Nu'.comp (Polynomial.C (p : ℚ_[p]) * X)) -
      algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) Dt *
        algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) ((tr.map (algebraMap ℤ_[p] ℚ_[p])).comp (Polynomial.C (p : ℚ_[p]) * X)) =
      (RatFunc.C (p : ℚ_[p]) * RatFunc.X) ^ N *
        algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) ((Q.map (algebraMap ℤ_[p] ℚ_[p])).comp (Polynomial.C (p : ℚ_[p]) * X)) := hE
  field_simp
  linear_combination hE'

end FarTail

section ContFar
variable {p : ℕ} [hp : Fact p.Prime]
variable {v : ℤ_[p]} {hv : IsUnit (1 - v)} {Sigma : Finset ℤ_[p]} {V : Type*} [AddCommGroup V]
  [Module ℚ_[p] V] {Z : ℤ_[p] → ℕ → V} {vone : V}

namespace Level1Fun
variable (L : Level1Fun p v hv Sigma V Z vone)

/-- **`cont_far`**: continuity of `Λ'` on the far factor. For `S` with poles only at the near set `-Σ`
and `U` a far factor, `Λ'(D^J(S Y^m U(pY))) = Σ_l υ_l p^l Λ'(D^J(S Y^{m+l}))`, as a limit of partial sums
in `V`. -/
theorem cont_far [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V]
    (J m : ℕ) {S : RatFunc ℚ_[p]} (hS : S ∈ DomS (polePos Sigma)) {U : RatFunc ℚ_[p]}
    (hU : FarFactor U) :
    Filter.Tendsto (fun N => ∑ l ∈ Finset.range N,
        (farCoeff U l * (p : ℚ_[p]) ^ l) • L.lamTilde J S (m + l))
      Filter.atTop (nhds (L.jet J (S * RatFunc.X ^ m * farSub p U))) := by
  obtain ⟨Wd, hWd, htail⟩ := far_tail hU
  choose G0 hG0 using htail
  set F := S * RatFunc.X ^ m with hFdef
  have hF : F ∈ DomS (polePos Sigma) :=
    (DomS (polePos Sigma)).mul_mem hS (regZ_mem_DomS ((RegZ p).pow_mem X_mem_RegZ m))
  have hW : F * Wd ∈ DomS (polePos Sigma) := (DomS (polePos Sigma)).mul_mem hF (regZ_mem_DomS hWd)
  have hps : ∀ N, ∑ l ∈ Finset.range N, (farCoeff U l * (p : ℚ_[p]) ^ l) • L.lamTilde J S (m + l) =
      L.jet J (F * algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (∑ l ∈ Finset.range N,
        Polynomial.C (farCoeff U l * (p : ℚ_[p]) ^ l) * X ^ l)) := by
    intro N
    rw [map_sum (algebraMap ℚ_[p][X] (RatFunc ℚ_[p])), Finset.mul_sum, map_sum (L.jet J)]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have e : F * algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Polynomial.C (farCoeff U l * (p : ℚ_[p]) ^ l) * X ^ l) =
        (farCoeff U l * (p : ℚ_[p]) ^ l) • (S * RatFunc.X ^ (m + l)) := by
      rw [map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul, hFdef, pow_add]
      ring
    rw [e, map_smul]
    rfl
  have hdiff : ∀ N, L.jet J (F * farSub p U) - ∑ l ∈ Finset.range N,
      (farCoeff U l * (p : ℚ_[p]) ^ l) • L.lamTilde J S (m + l) =
      L.jet J ((F * Wd) * (RatFunc.C ((p : ℚ_[p]) ^ N) *
        algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) ((G0 N).map (algebraMap ℤ_[p] ℚ_[p])))) := by
    intro N
    rw [hps N, ← map_sub, ← mul_sub, hG0 N]
    congr 1
    ring
  have hlim := jet_tendsto_zero L J hW G0
  have hlim' : Filter.Tendsto (fun N => L.jet J (F * farSub p U) - ∑ l ∈ Finset.range N,
      (farCoeff U l * (p : ℚ_[p]) ^ l) • L.lamTilde J S (m + l)) Filter.atTop (nhds 0) := by
    simpa only [hdiff] using hlim
  have := (tendsto_const_nhds (x := L.jet J (F * farSub p U))).sub hlim'
  simpa using this

end Level1Fun
end ContFar
section ZShift
variable {p : ℕ} [hp : Fact p.Prime]
variable {v : ℤ_[p]} {hv : IsUnit (1 - v)} {Sigma : Finset ℤ_[p]} {V : Type*} [AddCommGroup V]
  [Module ℚ_[p] V] {Z : ℤ_[p] → ℕ → V} {vone : V}

namespace Level1Fun
variable (L : Level1Fun p v hv Sigma V Z vone)
include L

/-- **[DNJ] (1.3)**, the iterated chain: `Z(θ+b) j = v^{-b} Z θ j - Σ_{w=1}^b v^{-w} (θ+b-w)^{-(j+1)}`
(written with `u = b - w`), for `θ, θ+1, …, θ+b ∈ Σ` and `v ≠ 0`. -/
theorem Z_shift (hv0 : (v : ℚ_[p]) ≠ 0) (θ : ℤ_[p]) (j b : ℕ)
    (hmem : ∀ u ≤ b, θ + (u : ℤ_[p]) ∈ Sigma)
    (hne : ∀ u, 1 ≤ u → u ≤ b → (θ : ℚ_[p]) + u ≠ 1) :
    Z (θ + (b : ℤ_[p])) j = ((v : ℚ_[p])⁻¹) ^ b • Z θ j -
      (∑ u ∈ Finset.range b, ((v : ℚ_[p])⁻¹) ^ (b - u) * (((θ : ℚ_[p]) + u) ^ (j + 1))⁻¹) • vone := by
  induction b with
  | zero => simp
  | succ b ih =>
    have ih' := ih (fun u hu => hmem u (by omega)) (fun u h1 h2 => hne u h1 (by omega))
    have hch := L.chain (θ + ((b + 1 : ℕ) : ℤ_[p])) (hmem (b + 1) le_rfl)
      (by
        have e : θ + ((b + 1 : ℕ) : ℤ_[p]) - 1 = θ + (b : ℤ_[p]) := by push_cast; ring
        rw [e]; exact hmem b (by omega))
      (by
        have := hne (b + 1) (by omega) le_rfl
        intro h; apply this; push_cast at h ⊢; exact h) j
    have e1 : θ + ((b + 1 : ℕ) : ℤ_[p]) - 1 = θ + (b : ℤ_[p]) := by push_cast; ring
    have e2 : (((θ + ((b + 1 : ℕ) : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) - 1) = (θ : ℚ_[p]) + b := by
      push_cast; ring
    rw [e1, e2] at hch
    set w : ℚ_[p] := (v : ℚ_[p])⁻¹ with hw
    have hvw : (v : ℚ_[p]) * w = 1 := mul_inv_cancel₀ hv0
    have hZ : Z (θ + ((b + 1 : ℕ) : ℤ_[p])) j =
        w • (Z (θ + (b : ℤ_[p])) j - (((θ : ℚ_[p]) + b) ^ (j + 1))⁻¹ • vone) := by
      have : Z (θ + (b : ℤ_[p])) j - (((θ : ℚ_[p]) + b) ^ (j + 1))⁻¹ • vone =
          (v : ℚ_[p]) • Z (θ + ((b + 1 : ℕ) : ℤ_[p])) j := by rw [hch]; abel
      rw [this, smul_smul, mul_comm, hvw, one_smul]
    have key : ∑ u ∈ Finset.range (b + 1), w ^ (b + 1 - u) * (((θ : ℚ_[p]) + u) ^ (j + 1))⁻¹ =
        w * (∑ u ∈ Finset.range b, w ^ (b - u) * (((θ : ℚ_[p]) + u) ^ (j + 1))⁻¹) +
          w * (((θ : ℚ_[p]) + b) ^ (j + 1))⁻¹ := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl (fun u hu => ?_)
        have : b + 1 - u = (b - u) + 1 := by have := Finset.mem_range.1 hu; omega
        rw [this, pow_succ]; ring
      · simp
    rw [hZ, ih', key]
    module

end Level1Fun
end ZShift

end CatalanCore.Uniform.Content.Generic.TheoremD.Existence
