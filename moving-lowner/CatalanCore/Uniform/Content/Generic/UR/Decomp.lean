module

public import CatalanCore.Uniform.Content.Generic.UR.LocalForm
public import CatalanCore.Uniform.Content.Generic.UR.InfForm
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# The disc decomposition, the integrality of the class forms, the pooled ladder, LOC (UR steps 1–3)

* `pointFormG_eq_sum_classes`: `Σ_P ℒ_P = Σ_{ρ mod p} ℒ_{C_ρ}`; `fullFormG_eq`: `ℒ_𝒫 = Σ_C ℒ_C + ℒ_∞`
  (`ℒ_∞` is the polynomial part of the weight plus the Inf points, given as a form: data).
* `decomp_matrix`, `decomp_gram`: the matrix of the full form is the sum of the class matrices plus the
  `∞` matrix, for every additive matrix constructor (every pairing).
* `classForm_integral`: over `ℤ_p`, `ℒ_C (g)` has valuation `≥ N_C + 1` on every integral polynomial `g`
  (the points of the class reduce to one point mod `p`: the bulk regime), i.e. `ℒ_C / p^{N_C+1}` is
  integral.
* `pooled_hankel_minorRel`, `pooled_hankel_det_ge`: the local–global ladder for a sum of class Hankel
  matrices: the rungs are pooled (sigma-union) and `v (det Σ_C H_C) ≥` the sum of the `h` smallest.
* `loc_rungs`: LOC in the lower-bound form: the relation depends on `(N_C, J, h)` only.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset
open scoped Matrix

noncomputable section

section Decomp

variable {K : Type*} [Field K]

/-- The class labels `0, …, p − 1`. -/
def labels (p : ℕ) : Finset ℤ := Finset.Ico (0 : ℤ) (p : ℤ)

lemma emod_mem_labels {p : ℕ} (hp : 0 < p) (a : ℤ) : a % (p : ℤ) ∈ labels p := by
  unfold labels
  rw [Finset.mem_Ico]
  exact ⟨Int.emod_nonneg _ (by exact_mod_cast hp.ne'), Int.emod_lt_of_pos _ (by exact_mod_cast hp)⟩

/-- **Disc decomposition (UR step 1).**  `ℒ_𝒫 = Σ_P ℒ_P` is the sum of the class forms. -/
theorem pointFormG_eq_sum_classes (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) {p : ℕ}
    (hp : 0 < p) :
    pointFormG conf J Ω c = ∑ ρ ∈ labels p, classFormG conf J Ω c p ρ := by
  ext Γ
  rw [LinearMap.sum_apply]
  unfold pointFormG classFormG
  simp only [formG_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : ℤ => a % (p : ℤ)) (t := labels p)
    (fun a _ => emod_mem_labels hp a) (fun a => conf.readJet J Ω c a (Γ a))]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hρ' : ρ % (p : ℤ) = ρ := by
    unfold labels at hρ
    rw [Finset.mem_Ico] at hρ
    exact Int.emod_eq_of_lt hρ.1 hρ.2
  simp only [Conf.cls, hρ']

/-- The full form: the local forms of all the points plus the form `ℒ_∞` at infinity (the polynomial part of
the weight and the Inf points; data of the point form). -/
def fullFormG (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (Linf : Germs K →ₗ[K] K) :
    Germs K →ₗ[K] K :=
  pointFormG conf J Ω c + Linf

theorem fullFormG_eq (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (Linf : Germs K →ₗ[K] K) {p : ℕ}
    (hp : 0 < p) :
    fullFormG conf J Ω c Linf = ∑ ρ ∈ labels p, classFormG conf J Ω c p ρ + Linf := by
  rw [fullFormG, pointFormG_eq_sum_classes conf J Ω c hp]

/-- **The matrix of the full form is the sum of the class matrices plus the `∞` matrix**, for every
additive matrix constructor `M` (the Gram matrix of any pairing, see `gramAdd`). -/
theorem decomp_matrixG {m n : Type*} (M : (Germs K →ₗ[K] K) →+ Matrix m n K) (conf : Conf) (J : ℕ)
    (Ω : ℤ → ℕ → K) (c : ℤ → K) (Linf : Germs K →ₗ[K] K) {p : ℕ} (hp : 0 < p) :
    M (fullFormG conf J Ω c Linf) = ∑ ρ ∈ labels p, M (classFormG conf J Ω c p ρ) + M Linf := by
  rw [fullFormG_eq conf J Ω c Linf hp, map_add, map_sum]

/-- The Gram matrix of a form on a pair-indexed family of test germs is additive in the form. -/
def gramAdd {h : ℕ} (Φ : Fin h → Fin h → Germs K) : (Germs K →ₗ[K] K) →+ Matrix (Fin h) (Fin h) K where
  toFun L := gramG L Φ
  map_zero' := by ext; simp [gramG]
  map_add' L L' := by ext; simp [gramG]

/-- **Disc decomposition of a Gram matrix (UR step 1).**  `M = Σ_C M_C + M_∞` for every pairing. -/
theorem decomp_gramG {h : ℕ} (Φ : Fin h → Fin h → Germs K) (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K)
    (c : ℤ → K) (Linf : Germs K →ₗ[K] K) {p : ℕ} (hp : 0 < p) :
    gramG (fullFormG conf J Ω c Linf) Φ =
      ∑ ρ ∈ labels p, gramG (classFormG conf J Ω c p ρ) Φ + gramG Linf Φ :=
  decomp_matrixG (gramAdd Φ) conf J Ω c Linf hp


/-! ### The exact decomposition with the defined `ℒ_∞` (spec C3), polynomial test functions -/

section FullForm

/-- **The full form on polynomial test functions**: `Σ_P ℒ_P + ℒ_∞`, with `ℒ_∞ = inf` (for the
construction, `inf = infForm kind J k₀ conf`, the defined polynomial part). -/
def fullForm (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (inf : PolyForm K) : PolyForm K :=
  PolyForm.ofGerms (pointFormG conf J Ω c) + inf

theorem fullForm_eq (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (inf : PolyForm K) {p : ℕ}
    (hp : 0 < p) :
    fullForm conf J Ω c inf = ∑ ρ ∈ labels p, classForm conf J Ω c p ρ + inf := by
  unfold fullForm classForm PolyForm.ofGerms
  rw [pointFormG_eq_sum_classes conf J Ω c hp]
  ext g
  simp [LinearMap.sum_apply]

/-- **Exact decomposition of the matrix of the full form**, for every additive matrix constructor on
polynomial forms (the Gram matrix of any polynomial pairing, see `gramPAdd`). -/
theorem decomp_matrix {m n : Type*} (M : PolyForm K →+ Matrix m n K) (conf : Conf) (J : ℕ)
    (Ω : ℤ → ℕ → K) (c : ℤ → K) (inf : PolyForm K) {p : ℕ} (hp : 0 < p) :
    M (fullForm conf J Ω c inf) = ∑ ρ ∈ labels p, M (classForm conf J Ω c p ρ) + M inf := by
  rw [fullForm_eq conf J Ω c inf hp, map_add, map_sum]

/-- The Gram matrix of a polynomial form on two polynomial test families is additive in the form. -/
def gramPAdd {h : ℕ} (u w : Fin h → Polynomial K) : PolyForm K →+ Matrix (Fin h) (Fin h) K where
  toFun L := gram L u w
  map_zero' := by ext; simp [gram]
  map_add' L L' := by ext; simp [gram]

/-- **The disc decomposition of a Gram matrix, exact** (UR step 1): with `inf := infForm kind J k₀ conf`
the equation involves no free `ℒ_∞`. -/
theorem decomp_gram {h : ℕ} (u w : Fin h → Polynomial K) (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K)
    (c : ℤ → K) (inf : PolyForm K) {p : ℕ} (hp : 0 < p) :
    gram (fullForm conf J Ω c inf) u w =
      ∑ ρ ∈ labels p, gram (classForm conf J Ω c p ρ) u w + gram inf u w :=
  decomp_matrix (gramPAdd u w) conf J Ω c inf hp

end FullForm

end Decomp

/-! ### Integrality of the class forms -/

section Integrality

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

lemma jetGerm_X_pow_bd {a : K} (hint : ∀ n : ℤ, 0 ≤ v ((n : ℤ) : K)) (ha : 0 ≤ v a) (m : ℕ) :
    Bd v 0 (jetGerm a ((Polynomial.X : Polynomial K) ^ m)) := by
  intro k
  have htay : Polynomial.taylor a ((Polynomial.X : Polynomial K) ^ m) =
      (Polynomial.X + Polynomial.C a) ^ m := by
    rw [Polynomial.taylor_pow, Polynomial.taylor_X]
  show _ ≤ v (PowerSeries.coeff k (PowerSeries.mk fun i =>
    (Polynomial.taylor a ((Polynomial.X : Polynomial K) ^ m)).coeff i))
  rw [PowerSeries.coeff_mk, htay, Polynomial.coeff_X_add_C_pow, AddValuation.map_mul,
    AddValuation.map_pow]
  have h2 : 0 ≤ v (((m.choose k : ℕ) : K)) := by
    have := hint ((m.choose k : ℕ) : ℤ)
    simpa using this
  have hk : (((0 : ℤ) - (k : ℤ) : ℤ) : WithTop ℤ) ≤ 0 := by
    have : (((0 : ℤ) - (k : ℤ) : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) :=
      WithTop.coe_le_coe.mpr (by omega)
    simpa using this
  exact le_trans hk (add_nonneg (nsmul_nonneg ha _) h2)

/-- **Integrality of a class form on monomials (UR step 1).**  `v (ℒ_C (X^m)) ≥ N_C + 1`. -/
theorem classForm_X_pow_val {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ : ℤ}
    (hB : Bulk v conf p ρ) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k)) (m : ℕ) :
    ((conf.netC p ρ - J : ℤ) : WithTop ℤ) ≤ v (classForm conf J Ω c p ρ (Polynomial.X ^ m)) := by
  have := classFormG_val (J := J) hB hΩ hc (Γ := polyGerms ((Polynomial.X : Polynomial K) ^ m)) (W := 0)
    (fun a _ => by
      have := jetGerm_X_pow_bd (v := v) (a := (a : K)) hB.int (hB.int a) m
      exact this)
  simpa [classForm, PolyForm.ofGerms, sub_eq_add_neg] using this

/-- **Integrality of a class form (UR step 1).**  Over the valuation ring, `ℒ_C` takes values of
valuation `≥ N_C + 1` on every polynomial with integral coefficients: `ℒ_C / p^{N_C+1}` is integral. -/
theorem classForm_integral {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ : ℤ}
    (hB : Bulk v conf p ρ) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k))
    (g : Polynomial K) (hg : ∀ i, 0 ≤ v (g.coeff i)) :
    ((conf.netC p ρ - J : ℤ) : WithTop ℤ) ≤ v (classForm conf J Ω c p ρ g) := by
  rw [Polynomial.as_sum_range' g (g.natDegree + 1) (Nat.lt_succ_self _), map_sum]
  refine AddValuation.map_le_sum v fun m _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
    AddValuation.map_mul]
  exact le_trans (classForm_X_pow_val hB hΩ hc m) (le_add_of_nonneg_left (hg m))

end Integrality

/-! ### The pooled ladder for a sum of class Hankel matrices (UR step 2) and LOC -/

section Pooled

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- The L1 rung of the rung index `(ρ, i)`: `N_{C_ρ} − J + 2 i`. -/
def rungL1 (conf : Conf) (p : ℕ) (J : ℕ) (h : ℕ) : (Σ _ : ℤ, Fin h) → ℤ :=
  fun x => (conf.netC p x.1 - J) + 2 * ((x.2 : ℕ) : ℤ)

/-- **Local–global ladder (UR step 2) for the class Hankel matrices.**  Over any set `u` of classes in the
bulk regime, the sum of the class Hankel matrices satisfies the rung relation on the pooled (sigma) rung
list: the elementary divisors below the critical level are the union of the local ones. -/
theorem pooled_hankel_minorRel {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ}
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (h : ℕ) (u : Finset ℤ)
    (hB : ∀ ρ ∈ u, Bulk v conf p ρ) (hc : ∀ k, 0 ≤ v (c k))
    (β : ℤ → ℤ) (hβ : ∀ ρ ∈ u, β ρ % (p : ℤ) = ρ % (p : ℤ)) :
    MinorRelOn v (fun x : (Σ _ : ℤ, Fin h) => ∃ ρ ∈ u, x.1 = ρ) (rungL1 conf p J h)
      (∑ ρ ∈ u, gramG (classFormG conf J Ω c p ρ) (monoFam K h)) := by
  refine MinorRelOn.finsum (rungL1 conf p J h) (fun ρ x => x.1 = ρ)
    (fun t t' hne i hi hi' => hne (hi.symm.trans hi')) _ u fun ρ hρ => ?_
  have := classHankel_minorRel (J := J) (hB ρ hρ) hΩ hc (hβ ρ hρ) h
  intro j f g
  rcases this j f g with h0 | ⟨S, hS, -, hv⟩
  · exact Or.inl h0
  · refine Or.inr ⟨S.map ⟨fun i : Fin h => (⟨ρ, i⟩ : Σ _ : ℤ, Fin h), fun i i' hii => by
      simpa using hii⟩, by simp [hS], fun x hx => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        rfl, ?_⟩
    rw [Finset.sum_map]
    exact hv

/-- **The ladder** (UR step 2): `v (det Σ_C H_C) ≥` the sum of the `h` smallest pooled rungs. -/
theorem pooled_hankel_det_ge {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ}
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (h : ℕ) (u : Finset ℤ)
    (hB : ∀ ρ ∈ u, Bulk v conf p ρ) (hc : ∀ k, 0 ≤ v (c k))
    (β : ℤ → ℤ) (hβ : ∀ ρ ∈ u, β ρ % (p : ℤ) = ρ % (p : ℤ))
    (S : Finset (Σ _ : ℤ, Fin h)) (hS : S.card = h) (hSu : ∀ x ∈ S, ∃ ρ ∈ u, x.1 = ρ)
    (hmin : ∀ T : Finset (Σ _ : ℤ, Fin h), (∀ x ∈ T, ∃ ρ ∈ u, x.1 = ρ) → T.card = S.card →
      ∑ x ∈ S, rungL1 conf p J h x ≤ ∑ x ∈ T, rungL1 conf p J h x) :
    ((∑ x ∈ S, rungL1 conf p J h x : ℤ) : WithTop ℤ) ≤
      v (∑ ρ ∈ u, gramG (classFormG conf J Ω c p ρ) (monoFam K h)).det := by
  have := pooled_hankel_minorRel (J := J) hΩ h u hB hc β hβ
  exact MinorRelOn.det_ge this S (by simpa using hS) hmin

/-- **LOC (UR step 3), lower-bound form.**  The valuation data of the class matrix, namely the rung
relation for the L1 rungs `e + 2i`, depend only on `e = N_C − J` and `h`: two classes of two weights with the
same net order and jet order satisfy the same relation. (Exact minor valuations are not functions of
`δ(C)`: the unit parts of `κ_P`, in particular the coefficients `c_a`, cancel differently; see the NOTES.) -/
theorem loc_L1 {conf conf' : Conf} {J : ℕ} {Ω Ω' : ℤ → ℕ → K} {c c' : ℤ → K} {p : ℕ} {ρ ρ' : ℤ}
    (hB : Bulk v conf p ρ) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k))
    (hB' : Bulk v conf' p ρ') (hΩ' : ∀ a s, 0 ≤ v (Ω' a s)) (hc' : ∀ k, 0 ≤ v (c' k))
    (hnet : conf.netC p ρ = conf'.netC p ρ') {β β' : ℤ} (hβ : β % (p : ℤ) = ρ % (p : ℤ))
    (hβ' : β' % (p : ℤ) = ρ' % (p : ℤ)) (h : ℕ) :
    ∃ a : Fin h → ℤ,
      MinorRel v a (gramG (classFormG conf J Ω c p ρ) (monoFam K h)) ∧
      MinorRel v a (gramG (classFormG conf' J Ω' c' p ρ') (monoFam K h)) :=
  ⟨fun i => (conf.netC p ρ - J) + 2 * ((i : ℕ) : ℤ), classHankel_minorRel hB hΩ hc hβ h, by
    have := classHankel_minorRel (J := J) hB' hΩ' hc' hβ' h
    rwa [← hnet] at this⟩

end Pooled

end

end CatalanCore.Uniform.Content.Generic.UR
