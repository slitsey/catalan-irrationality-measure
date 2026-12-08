module

public import CatalanCore.Uniform.Content.Generic.TheoremD.Rat
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Theorem D, layer 2b: the distribution identity `R(Tg) = p^i β(g)` (row C06)

Over a field `K` of characteristic 0 and a level-1 interpolation model `Model D F` (a field `F` of
level-1 functions with the translation `τ`, the expansion `J` at `y = -1`, and class units `u_k`
satisfying the `Γ_p` recurrences (U2), (U3)), `identity_of_model` proves, for EVERY linear functional
`Λ'` on `F` that satisfies the level-1 contiguity relation `Λ'(T'h) = β'(h)` on the domain `Dp`,
that the class sum `R(g) = Σ_{k<p} Λ'(W_k · g(k + p y))` satisfies `R(Tg) = p^i β(g)`.

The class weights are `W_k = z^k ∏φ_a/∏φ_b · u_k` (`DData.W`); their contiguity across the classes
(Lemma W(2), (3): `rel2`, `rel3`) is derived from (U2), (U3), and the boundary computation uses the
dilation `dil` of expansions.  `rankZeroModel` is a concrete, unconditional model for `r = 0`.

NOT PROVED here (see `TheoremD.lean`): that for `r ≥ 1` a model with analytic units exists
(Lemma Γ), and that a level-1 functional `Λ'` exists on an analytic domain in cases (I)–(IV)
(Proposition E).
-/

namespace CatalanCore.Uniform.Content.Generic.TheoremD

open Polynomial Finset
open scoped LaurentSeries RatFunc

/-- numerical data of a level-0 datum `(z; a; b; i)` with its Dwork primes and residues. -/
structure DData (K : Type*) [Field K] where
  p : ℕ
  hp : (p : K) ≠ 0
  r : ℕ
  z : K
  a : Fin r → K
  b : Fin r → K
  a' : Fin r → K
  b' : Fin r → K
  da : Fin r → ℕ
  db : Fin r → ℕ
  i : ℕ
  da_lt : ∀ j, da j < p
  db_lt : ∀ j, db j < p
  ha : ∀ j, a j + (da j : K) = p * a' j
  hb : ∀ j, b j + (db j : K) = p * b' j

section Level0
variable {K : Type*} [Field K] (D : DData K)

lemma DData.p_pos : 0 < D.p := by
  rcases Nat.eq_zero_or_pos D.p with h | h
  · exact absurd (by simp [h]) D.hp
  · exact h

/-- `𝔞(k) = ∏ (k + a_j)`. -/
noncomputable def DData.A0 : RatFunc K := ∏ j, (RatFunc.X + RatFunc.C (D.a j))
/-- `𝔟(k) = ∏ (k + b_j)`. -/
noncomputable def DData.B0 : RatFunc K := ∏ j, (RatFunc.X + RatFunc.C (D.b j))
/-- `𝔞'(y) = ∏ (y + a_j')`. -/
noncomputable def DData.A1 : RatFunc K := ∏ j, (RatFunc.X + RatFunc.C (D.a' j))
/-- `𝔟'(y) = ∏ (y + b_j')`. -/
noncomputable def DData.B1 : RatFunc K := ∏ j, (RatFunc.X + RatFunc.C (D.b' j))

/-- the contiguity operator `(Tg)(k) = 𝔟(k-1) g(k-1) - z 𝔞(k) g(k)`. -/
noncomputable def DData.T0 (g : RatFunc K) : RatFunc K :=
  RatFunc.laurent (-1) (D.B0 * g) - RatFunc.C D.z * D.A0 * g

/-- the expansion at `-1`: `f(-1 + t)` as a Laurent series. -/
noncomputable def jet0 (f : RatFunc K) : LaurentSeries K := coeA (RatFunc.laurent (-1) f)

/-- regular: a power series. -/
def RegL (f : LaurentSeries K) : Prop := ∃ φ : PowerSeries K, f = (φ : LaurentSeries K)

/-- the boundary functional `β(g) = ∂^i (𝔟 g)(-1)`. -/
noncomputable def DData.beta0 (g : RatFunc K) : K :=
  (Nat.factorial D.i : K) * (jet0 (D.B0 * g)).coeff (D.i : ℤ)

end Level0

section Level1
variable {K : Type*} [Field K] (D : DData K) {F : Type*} [Field F] [Algebra K F]

lemma ι_C (ι : RatFunc K →ₐ[K] F) (c : K) : ι (RatFunc.C c) = algebraMap K F c := by
  rw [← RatFunc.algebraMap_eq_C]; exact ι.commutes c

lemma XaddC_ne (c : K) : (RatFunc.X + RatFunc.C c : RatFunc K) ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_add]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero c)

lemma lin_ne (k c : K) (hc : c ≠ 0) :
    (RatFunc.C k + RatFunc.C c * RatFunc.X : RatFunc K) ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C, ← map_mul, ← map_add]
  apply RatFunc.algebraMap_ne_zero
  intro h
  have := congrArg (fun r : K[X] => r.coeff 1) h
  simp [hc] at this

/-- the class substitution `g ↦ g(n + p y)` into the level-1 field. -/
noncomputable def DData.ev (ι : RatFunc K →ₐ[K] F) (n : ℕ) : RatFunc K →ₐ[K] F :=
  ι.comp (subAlg (n : K) (D.p : K) D.hp)

/-- `p (y + c')`. -/
noncomputable def DData.P (ι : RatFunc K →ₐ[K] F) (c' : K) : F :=
  ι (RatFunc.C (D.p : K) * (RatFunc.X + RatFunc.C c'))

/-- the flavour factor `(p (y + c'))^{[d < k]}`. -/
noncomputable def DData.flav (ι : RatFunc K →ₐ[K] F) (d : ℕ) (c' : K) (k : ℕ) : F :=
  if d < k then D.P ι c' else 1

/-- the unit-side factor of `c + m + p y`: 1 if `p ∣ c + m`, else the linear factor. -/
noncomputable def DData.chi (ι : RatFunc K →ₐ[K] F) (d : ℕ) (c : K) (m : ℕ) : F :=
  if d = m then 1 else ι (RatFunc.C (c + m) + RatFunc.C (D.p : K) * RatFunc.X)

/-- the class weight `W_k = z^k ∏φ_a/∏φ_b · u_k`. -/
noncomputable def DData.W (ι : RatFunc K →ₐ[K] F) (u : ℕ → F) (k : ℕ) : F :=
  algebraMap K F (D.z ^ k) *
    ((∏ j, D.flav ι (D.da j) (D.a' j) k) / ∏ j, D.flav ι (D.db j) (D.b' j) k) * u k

/-- the level-1 interpolation model: a field `F` of level-1 functions with the translation `τ`
(`y ↦ y+1`), the expansion `J` at `y = -1`, and the class units `u_k` satisfying the `Γ_p`
recurrences (U2), (U3) and `u_0 = 1 + O(y^{i+1})`. -/
structure Model (D : DData K) (F : Type*) [Field F] [Algebra K F] where
  ι : RatFunc K →ₐ[K] F
  τ : F ≃ₐ[K] F
  hτ : ∀ f, τ (ι f) = ι (RatFunc.laurent 1 f)
  J : F →+* LaurentSeries K
  hJ : ∀ f, J (ι f) = coeA (RatFunc.laurent (-1) f)
  u : ℕ → F
  hU2 : ∀ m, m + 1 < D.p →
    u (m + 1) * ∏ j, D.chi ι (D.db j) (D.b j) m = (∏ j, D.chi ι (D.da j) (D.a j) m) * u m
  hU3 : τ (u 0) * ∏ j, D.chi ι (D.db j) (D.b j) (D.p - 1) =
    (∏ j, D.chi ι (D.da j) (D.a j) (D.p - 1)) * u (D.p - 1)
  hU0 : ∃ υ : PowerSeries K, J (τ (u 0)) = (υ : LaurentSeries K) ∧
    ∀ n ≤ D.i, PowerSeries.coeff n υ = if n = 0 then 1 else 0

/-- the level-1 operator `T'h = 𝔟'(y-1) h(y-1) - z^p 𝔞'(y) h(y)`. -/
noncomputable def DData.T1 (ι : RatFunc K →ₐ[K] F) (τ : F ≃ₐ[K] F) (h : F) : F :=
  τ.symm (ι D.B1 * h) - algebraMap K F (D.z ^ D.p) * ι D.A1 * h

/-- the level-1 boundary `β'(h) = ∂^i (𝔟' h)(-1)`. -/
noncomputable def DData.beta1 (J : F →+* LaurentSeries K) (ι : RatFunc K →ₐ[K] F) (h : F) : K :=
  (Nat.factorial D.i : K) * (J (ι D.B1 * h)).coeff (D.i : ℤ)

variable {D}

lemma C_p_ne : (RatFunc.C (D.p : K) : RatFunc K) ≠ 0 := by
  rw [← RatFunc.algebraMap_eq_C]; exact (_root_.map_ne_zero _).2 D.hp

lemma P_ne (ι : RatFunc K →ₐ[K] F) (c' : K) : D.P ι c' ≠ 0 := by
  unfold DData.P
  exact (_root_.map_ne_zero ι).2 (mul_ne_zero C_p_ne (XaddC_ne c'))

lemma flav_ne (ι : RatFunc K →ₐ[K] F) (d : ℕ) (c' : K) (k : ℕ) : D.flav ι d c' k ≠ 0 := by
  unfold DData.flav
  split_ifs
  · exact P_ne ι c'
  · exact one_ne_zero

lemma chi_ne (ι : RatFunc K →ₐ[K] F) (d : ℕ) (c : K) (m : ℕ) : D.chi ι d c m ≠ 0 := by
  unfold DData.chi
  split_ifs
  · exact one_ne_zero
  · exact (_root_.map_ne_zero ι).2 (lin_ne _ _ D.hp)

lemma ev_X_add_C (ι : RatFunc K →ₐ[K] F) (n : ℕ) (a : K) :
    D.ev ι n (RatFunc.X + RatFunc.C a) =
      ι (RatFunc.C (a + n) + RatFunc.C (D.p : K) * RatFunc.X) := by
  show ι (subAlg (n : K) (D.p : K) D.hp (RatFunc.X + RatFunc.C a)) = _
  rw [map_add, subAlg_X, subAlg_C]
  congr 1
  simp only [map_add]; ring

lemma fac (ι : RatFunc K →ₐ[K] F) (d : ℕ) (c c' : K) (hc : c + (d : K) = D.p * c') (m : ℕ) :
    ι (RatFunc.C (c + m) + RatFunc.C (D.p : K) * RatFunc.X) * D.flav ι d c' m =
      D.flav ι d c' (m + 1) * D.chi ι d c m := by
  unfold DData.flav DData.chi
  by_cases h1 : d = m
  · subst h1
    have : ι (RatFunc.C (c + (d : K)) + RatFunc.C (D.p : K) * RatFunc.X) = D.P ι c' := by
      unfold DData.P
      congr 1
      rw [hc]; simp only [map_mul]; ring
    rw [this]; simp
  · by_cases h2 : d < m
    · have h3 : d < m + 1 := by omega
      simp [h1, h2, h3, mul_comm]
    · have h3 : ¬ d < m + 1 := by omega
      simp [h1, h2, h3]

lemma fac_top (ι : RatFunc K →ₐ[K] F) (d : ℕ) (c c' : K) (hc : c + (d : K) = D.p * c')
    (hd : d < D.p) :
    ι (RatFunc.C (c + ((D.p - 1 : ℕ) : K)) + RatFunc.C (D.p : K) * RatFunc.X) *
        D.flav ι d c' (D.p - 1) = D.P ι c' * D.chi ι d c (D.p - 1) := by
  unfold DData.flav DData.chi
  by_cases h1 : d = D.p - 1
  · have : ι (RatFunc.C (c + ((D.p - 1 : ℕ) : K)) + RatFunc.C (D.p : K) * RatFunc.X) = D.P ι c' := by
      unfold DData.P
      congr 1
      rw [← h1, hc]; simp only [map_mul]; ring
    rw [this]; simp [h1]
  · have h2 : d < D.p - 1 := by omega
    simp [h1, h2, mul_comm]

lemma ev_prod (ι : RatFunc K →ₐ[K] F) (n : ℕ) (c : Fin D.r → K) :
    D.ev ι n (∏ j, (RatFunc.X + RatFunc.C (c j))) =
      ∏ j, ι (RatFunc.C (c j + n) + RatFunc.C (D.p : K) * RatFunc.X) := by
  rw [map_prod]
  exact Finset.prod_congr rfl (fun j _ => ev_X_add_C ι n (c j))

lemma prod_rel_A (ι : RatFunc K →ₐ[K] F) (m : ℕ) :
    D.ev ι m D.A0 * ∏ j, D.flav ι (D.da j) (D.a' j) m =
      (∏ j, D.flav ι (D.da j) (D.a' j) (m + 1)) * ∏ j, D.chi ι (D.da j) (D.a j) m := by
  unfold DData.A0
  rw [ev_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ => fac ι _ _ _ (D.ha j) m)

lemma prod_rel_B (ι : RatFunc K →ₐ[K] F) (m : ℕ) :
    D.ev ι m D.B0 * ∏ j, D.flav ι (D.db j) (D.b' j) m =
      (∏ j, D.flav ι (D.db j) (D.b' j) (m + 1)) * ∏ j, D.chi ι (D.db j) (D.b j) m := by
  unfold DData.B0
  rw [ev_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ => fac ι _ _ _ (D.hb j) m)

lemma prod_P (ι : RatFunc K →ₐ[K] F) (c' : Fin D.r → K) :
    ∏ j, D.P ι (c' j) =
      (algebraMap K F (D.p : K)) ^ D.r * ι (∏ j, (RatFunc.X + RatFunc.C (c' j))) := by
  unfold DData.P
  simp only [map_mul, map_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ι_C]

lemma top_rel_A (ι : RatFunc K →ₐ[K] F) :
    D.ev ι (D.p - 1) D.A0 * ∏ j, D.flav ι (D.da j) (D.a' j) (D.p - 1) =
      ((algebraMap K F (D.p : K)) ^ D.r * ι D.A1) * ∏ j, D.chi ι (D.da j) (D.a j) (D.p - 1) := by
  unfold DData.A0
  rw [ev_prod, ← Finset.prod_mul_distrib, show ((algebraMap K F (D.p : K)) ^ D.r * ι D.A1) =
    ∏ j, D.P ι (D.a' j) from (prod_P ι D.a').symm, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ => fac_top ι _ _ _ (D.ha j) (D.da_lt j))

lemma top_rel_B (ι : RatFunc K →ₐ[K] F) :
    D.ev ι (D.p - 1) D.B0 * ∏ j, D.flav ι (D.db j) (D.b' j) (D.p - 1) =
      ((algebraMap K F (D.p : K)) ^ D.r * ι D.B1) * ∏ j, D.chi ι (D.db j) (D.b j) (D.p - 1) := by
  unfold DData.B0
  rw [ev_prod, ← Finset.prod_mul_distrib, show ((algebraMap K F (D.p : K)) ^ D.r * ι D.B1) =
    ∏ j, D.P ι (D.b' j) from (prod_P ι D.b').symm, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ => fac_top ι _ _ _ (D.hb j) (D.db_lt j))

lemma W_zero (ι : RatFunc K →ₐ[K] F) (u : ℕ → F) : D.W ι u 0 = u 0 := by
  simp [DData.W, DData.flav]

lemma rel2 (M : Model D F) (m : ℕ) (hm : m + 1 < D.p) :
    D.W M.ι M.u (m + 1) * D.ev M.ι m D.B0 =
      algebraMap K F D.z * D.ev M.ι m D.A0 * D.W M.ι M.u m := by
  have hA := prod_rel_A (D := D) M.ι m
  have hB := prod_rel_B (D := D) M.ι m
  have hU := M.hU2 m hm
  have hPA : ∏ j, D.flav M.ι (D.da j) (D.a' j) m ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => flav_ne _ _ _ _
  have hPB : ∏ j, D.flav M.ι (D.db j) (D.b' j) m ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => flav_ne _ _ _ _
  have hPB1 : ∏ j, D.flav M.ι (D.db j) (D.b' j) (m + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => flav_ne _ _ _ _
  have hXB : ∏ j, D.chi M.ι (D.db j) (D.b j) m ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => chi_ne _ _ _ _
  have hAm := eq_div_of_mul_eq hPA hA
  have hBm := eq_div_of_mul_eq hPB hB
  have hu := eq_div_of_mul_eq hXB hU
  unfold DData.W
  rw [hAm, hBm, hu]
  simp only [map_pow]
  field_simp
  ring

lemma rel3 (M : Model D F) :
    M.τ (M.u 0) * D.ev M.ι (D.p - 1) D.B0 * (algebraMap K F (D.z ^ D.p) * M.ι D.A1) =
      algebraMap K F D.z * D.ev M.ι (D.p - 1) D.A0 * D.W M.ι M.u (D.p - 1) * M.ι D.B1 := by
  have hA := top_rel_A (D := D) M.ι
  have hB := top_rel_B (D := D) M.ι
  have hU := M.hU3
  have hPA : ∏ j, D.flav M.ι (D.da j) (D.a' j) (D.p - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => flav_ne _ _ _ _
  have hPB : ∏ j, D.flav M.ι (D.db j) (D.b' j) (D.p - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => flav_ne _ _ _ _
  have hXA : ∏ j, D.chi M.ι (D.da j) (D.a j) (D.p - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => chi_ne _ _ _ _
  have hAm := eq_div_of_mul_eq hPA hA
  have hBm := eq_div_of_mul_eq hPB hB
  have hu : M.u (D.p - 1) = (M.τ (M.u 0) * ∏ j, D.chi M.ι (D.db j) (D.b j) (D.p - 1)) /
      ∏ j, D.chi M.ι (D.da j) (D.a j) (D.p - 1) :=
    eq_div_of_mul_eq hXA (by rw [mul_comm]; exact hU.symm)
  have hz : D.z ^ D.p = D.z * D.z ^ (D.p - 1) := by
    rw [← pow_succ']; congr 1; have := D.p_pos; omega
  unfold DData.W
  rw [hAm, hBm, hu, hz]
  simp only [map_pow, map_mul]
  field_simp

end Level1

section Main
variable {K : Type*} [Field K] {D : DData K} {F : Type*} [Field F] [Algebra K F]

lemma ev_C (ι : RatFunc K →ₐ[K] F) (n : ℕ) (c : K) :
    D.ev ι n (RatFunc.C c) = algebraMap K F c := by
  show ι (subAlg (n : K) (D.p : K) D.hp (RatFunc.C c)) = _
  rw [subAlg_C, ι_C]

lemma ev_laurent_succ (ι : RatFunc K →ₐ[K] F) (m : ℕ) (f : RatFunc K) :
    D.ev ι (m + 1) (RatFunc.laurent (-1) f) = D.ev ι m f := by
  show ι (subAlg ((m + 1 : ℕ) : K) (D.p : K) D.hp (RatFunc.laurent (-1) f)) =
    ι (subAlg (m : K) (D.p : K) D.hp f)
  rw [sub_laurent]
  have : (((m + 1 : ℕ) : K) - 1) = (m : K) := by push_cast; ring
  rw [this]

lemma ι_laurent_neg (M : Model D F) (f : RatFunc K) :
    M.ι (RatFunc.laurent (-1) f) = M.τ.symm (M.ι f) := by
  have h : M.τ (M.ι (RatFunc.laurent (-1) f)) = M.ι f := by
    rw [M.hτ, RatFunc.laurent_laurent]; simp
  exact (M.τ.symm_apply_eq.2 h.symm).symm

lemma ev_zero_laurent (M : Model D F) (f : RatFunc K) :
    D.ev M.ι 0 (RatFunc.laurent (-1) f) = M.τ.symm (D.ev M.ι (D.p - 1) f) := by
  show M.ι (subAlg ((0 : ℕ) : K) (D.p : K) D.hp (RatFunc.laurent (-1) f)) =
    M.τ.symm (M.ι (subAlg (((D.p - 1 : ℕ)) : K) (D.p : K) D.hp f))
  have h1 : (((D.p - 1 : ℕ)) : K) = (D.p : K) - 1 := by
    rw [Nat.cast_sub D.p_pos]; simp
  rw [Nat.cast_zero, sub_laurent', ι_laurent_neg, h1]

lemma J_ev (M : Model D F) (f : RatFunc K) :
    M.J (D.ev M.ι (D.p - 1) f) = dil (D.p : K) D.hp (jet0 f) := by
  show M.J (M.ι (subAlg (((D.p - 1 : ℕ)) : K) (D.p : K) D.hp f)) = _
  have h1 : (((D.p - 1 : ℕ)) : K) = (D.p : K) - 1 := by
    rw [Nat.cast_sub D.p_pos]; simp
  rw [h1, M.hJ, ← sub_laurent', coeA_sub0]
  rfl

lemma tele_sum {G : Type*} [AddCommGroup G] (f s : ℕ → G) (p : ℕ) (hp : 1 ≤ p)
    (h : ∀ m, m + 1 < p → f (m + 1) = s m) :
    ∑ k ∈ Finset.range p, (f k - s k) = f 0 - s (p - 1) := by
  have key : ∀ n, n + 1 ≤ p → ∑ k ∈ Finset.range (n + 1), (f k - s k) = f 0 - s n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega), h n (by omega)]; abel
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simpa using key q le_rfl

lemma coeff_mul_of_one (υ ψ : PowerSeries K) (i : ℕ)
    (h : ∀ n ≤ i, PowerSeries.coeff n υ = if n = 0 then 1 else 0) :
    PowerSeries.coeff i (υ * ψ) = PowerSeries.coeff i ψ := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, i)]
  · simp [h 0 (Nat.zero_le _)]
  · intro b hb hne
    have hb' := Finset.HasAntidiagonal.mem_antidiagonal.1 hb
    have hle : b.1 ≤ i := by omega
    have : b.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by omega))
    rw [h b.1 hle]; simp [this]
  · intro hn; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) hn

/-- **Theorem D(2)**, the distribution identity, over a level-1 interpolation model: for every
(linear) contiguity functional `Λ'` for the level-1 datum on the domain `Dp`, the class sum
`R(g) = Σ_{k<p} Λ'(W_k · g(k + p y))` satisfies `R(Tg) = p^i β(g) · 1`. -/
theorem identity_of_model (M : Model D F) (Dp : Subalgebra K F) (R : Subalgebra K (RatFunc K))
    {V : Type*} [AddCommGroup V] [Module K V] (Λ : F →ₗ[K] V) (vone : V)
    (hX : (RatFunc.X : RatFunc K) ∈ R)
    (hW : ∀ k < D.p, D.W M.ι M.u k ∈ Dp) (hτu : M.τ (M.u 0) ∈ Dp)
    (hBinv : (M.ι D.B1)⁻¹ ∈ Dp)
    (hev : ∀ g ∈ R, ∀ n : ℕ, D.ev M.ι n g ∈ Dp)
    (hΛ : ∀ h ∈ Dp, RegL (M.J (M.ι D.B1 * h)) → D.T1 M.ι M.τ h ∈ Dp →
        Λ (D.T1 M.ι M.τ h) = D.beta1 M.J M.ι h • vone)
    (g : RatFunc K) (hg : g ∈ R) (hreg : RegL (jet0 (D.B0 * g))) (hT : D.T0 g ∈ R) :
    ∑ k ∈ Finset.range D.p, Λ (D.W M.ι M.u k * D.ev M.ι k (D.T0 g)) =
      ((D.p : K) ^ D.i * D.beta0 g) • vone := by
  have hB0 : D.B0 ∈ R := by
    unfold DData.B0
    exact Subalgebra.prod_mem _ (fun j _ => R.add_mem hX
      (by rw [← RatFunc.algebraMap_eq_C]; exact R.algebraMap_mem _))
  have hBg : D.B0 * g ∈ R := R.mul_mem hB0 hg
  have hterm : ∀ k, D.W M.ι M.u k * D.ev M.ι k (D.T0 g) =
      D.W M.ι M.u k * D.ev M.ι k (RatFunc.laurent (-1) (D.B0 * g)) -
        algebraMap K F D.z * D.W M.ι M.u k * (D.ev M.ι k D.A0 * D.ev M.ι k g) := by
    intro k
    have h1 : D.ev M.ι k (RatFunc.C D.z * D.A0 * g) =
        algebraMap K F D.z * (D.ev M.ι k D.A0 * D.ev M.ι k g) := by
      rw [mul_assoc, map_mul, ev_C, map_mul]
    rw [DData.T0, map_sub, h1]; ring
  have hfs : ∀ m, m + 1 < D.p →
      D.W M.ι M.u (m + 1) * D.ev M.ι (m + 1) (RatFunc.laurent (-1) (D.B0 * g)) =
        algebraMap K F D.z * D.W M.ι M.u m * (D.ev M.ι m D.A0 * D.ev M.ι m g) := by
    intro m hm
    rw [ev_laurent_succ, map_mul]
    calc D.W M.ι M.u (m + 1) * (D.ev M.ι m D.B0 * D.ev M.ι m g)
        = (D.W M.ι M.u (m + 1) * D.ev M.ι m D.B0) * D.ev M.ι m g := by ring
      _ = _ := by rw [rel2 M m hm]; ring
  have hsum : ∑ k ∈ Finset.range D.p, D.W M.ι M.u k * D.ev M.ι k (D.T0 g) =
      D.W M.ι M.u 0 * D.ev M.ι 0 (RatFunc.laurent (-1) (D.B0 * g)) -
        algebraMap K F D.z * D.W M.ι M.u (D.p - 1) *
          (D.ev M.ι (D.p - 1) D.A0 * D.ev M.ι (D.p - 1) g) := by
    simp_rw [hterm]
    exact tele_sum _ _ D.p D.p_pos hfs
  -- the auxiliary function h
  set E := D.ev M.ι (D.p - 1) (D.B0 * g) with hE
  have hB1ne : M.ι D.B1 ≠ 0 := by
    apply (_root_.map_ne_zero M.ι).2
    unfold DData.B1
    exact Finset.prod_ne_zero_iff.2 fun j _ => XaddC_ne _
  set h := M.τ (M.u 0) * E * (M.ι D.B1)⁻¹ with hh
  have hBh : M.ι D.B1 * h = M.τ (M.u 0) * E := by
    rw [mul_comm, hh, inv_mul_cancel_right₀ hB1ne]
  have hT1 : D.T1 M.ι M.τ h = ∑ k ∈ Finset.range D.p, D.W M.ι M.u k * D.ev M.ι k (D.T0 g) := by
    rw [hsum, DData.T1, hBh, map_mul, AlgEquiv.symm_apply_apply, ev_zero_laurent, W_zero]
    congr 1
    have h3 := rel3 M
    have hmul : D.ev M.ι (D.p - 1) (D.B0 * g) = D.ev M.ι (D.p - 1) D.B0 * D.ev M.ι (D.p - 1) g :=
      map_mul _ _ _
    rw [hh, hE, hmul]
    field_simp
    linear_combination (D.ev M.ι (D.p - 1) g) * h3
  have hmemT1 : D.T1 M.ι M.τ h ∈ Dp := by
    rw [hT1]
    exact Subalgebra.sum_mem _ (fun k hk => Subalgebra.mul_mem _
      (hW k (Finset.mem_range.1 hk)) (hev _ hT k))
  have hmemh : h ∈ Dp := Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hτu (hev _ hBg _)) hBinv
  -- the boundary
  obtain ⟨υ, hυ, hυ0⟩ := M.hU0
  obtain ⟨φ, hφ⟩ := hreg
  have hJ : M.J (M.ι D.B1 * h) =
      ((υ * PowerSeries.rescale (D.p : K) φ : PowerSeries K) : LaurentSeries K) := by
    rw [hBh, map_mul, hυ, hE, J_ev, hφ, dil_coe, PowerSeries.coe_mul]
  have hregh : RegL (M.J (M.ι D.B1 * h)) := ⟨_, hJ⟩
  have hbeta : D.beta1 M.J M.ι h = (D.p : K) ^ D.i * D.beta0 g := by
    unfold DData.beta1 DData.beta0
    rw [hJ, hφ, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
      coeff_mul_of_one υ _ D.i hυ0, PowerSeries.coeff_rescale]
    ring
  rw [Finset.sum_congr rfl (fun k _ => rfl), ← map_sum, ← hT1, hΛ h hmemh hregh hmemT1, hbeta]

end Main

section RankZero
variable {K : Type*} [Field K]

noncomputable def laurentEquiv : RatFunc K ≃ₐ[K] RatFunc K :=
  AlgEquiv.ofAlgHom (RatFunc.laurent 1) (RatFunc.laurent (-1))
    (AlgHom.ext fun x => by simp [RatFunc.laurent_laurent])
    (AlgHom.ext fun x => by simp [RatFunc.laurent_laurent])

/-- For `r = 0` the level-1 model is concrete and unconditional: `F = K(y)`, `u = 1`. -/
noncomputable def rankZeroModel (D : DData K) (hr : D.r = 0) : Model D (RatFunc K) where
  ι := AlgHom.id K (RatFunc K)
  τ := laurentEquiv
  hτ := fun f => by simp [laurentEquiv]
  J := coeA.comp (RatFunc.laurent (-1)).toRingHom
  hJ := fun f => by simp
  u := fun _ => 1
  hU2 := fun m _ => by
    have : IsEmpty (Fin D.r) := ⟨fun j => by have := j.2; omega⟩
    simp
  hU3 := by
    have : IsEmpty (Fin D.r) := ⟨fun j => by have := j.2; omega⟩
    simp
  hU0 := ⟨1, by simp, fun n _ => by simp [PowerSeries.coeff_one]⟩

end RankZero

end CatalanCore.Uniform.Content.Generic.TheoremD
