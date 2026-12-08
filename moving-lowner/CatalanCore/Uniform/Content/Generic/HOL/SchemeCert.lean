module

public import CatalanCore.Uniform.Content.Generic.HOL.SchemeCovers

@[expose] public section

/-!
# A certificate for `SchemeCovers` (ledger entry C07)

For operator kinds with no general lemma (higher-order θ-operators), a *certificate* supplies the
exponents as rational literals; the factorisations of the indicial polynomials, the factorisation of
the singular polynomial `s` into rational linear factors, and the regularity at each finite point are
checked identities, and `SchemeCert.covers` turns the certificate into `SchemeCovers`.
The certificate is generic; only its literals are per root.  It applies when all finite singular points
are rational (`s` splits over `ℚ`); orbit-field points need the general `SchemeCovers` Prop.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial

noncomputable section

/-! ### Transport along field homomorphisms (conjugate points have the same exponents) -/

section Hom

variable {K : Type*} [Field K] {L1 L2 : Type*} [Field L1] [Field L2] [Algebra K L1] [Algebra K L2]

theorem ThetaOperator.localTaylor_hom (Op : ThetaOperator K) (φ : L1 →+* L2)
    (hφ : ∀ k, φ (algebraMap K L1 k) = algebraMap K L2 k) (x : L1) (i : ℕ) :
    Op.localTaylor (φ x) i = (Op.localTaylor x i).map φ := by
  unfold ThetaOperator.localTaylor
  rw [Polynomial.map_taylor, Polynomial.map_map]
  have : φ.comp (algebraMap K L1) = algebraMap K L2 := RingHom.ext hφ
  rw [this]

theorem ThetaOperator.localShift_hom (Op : ThetaOperator K) (φ : L1 →+* L2)
    (hφ : ∀ k, φ (algebraMap K L1 k) = algebraMap K L2 k) (x : L1) :
    Op.localShift (φ x) = Op.localShift x := by
  unfold ThetaOperator.localShift
  have : ∀ i, (Op.localTaylor (φ x) i).natTrailingDegree = (Op.localTaylor x i).natTrailingDegree := by
    intro i
    rw [ThetaOperator.localTaylor_hom Op φ hφ, natTrailingDegree_map_inj φ (RingHom.injective _)]
  simp only [this]

theorem ThetaOperator.localIndicial_hom (Op : ThetaOperator K) (φ : L1 →+* L2)
    (hφ : ∀ k, φ (algebraMap K L1 k) = algebraMap K L2 k) (x : L1) :
    Op.localIndicial (φ x) = (Op.localIndicial x).map φ := by
  unfold ThetaOperator.localIndicial
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, descPochhammer_map, ThetaOperator.localShift_hom Op φ hφ,
    ThetaOperator.localTaylor_hom Op φ hφ]
  congr 1
  split_ifs
  · rw [Polynomial.coeff_map]
  · simp

theorem ThetaOperator.isRegularAt_hom (Op : ThetaOperator K) (φ : L1 →+* L2)
    (hφ : ∀ k, φ (algebraMap K L1 k) = algebraMap K L2 k) (x : L1)
    (h : Op.IsRegularAt x) : Op.IsRegularAt (φ x) := by
  unfold ThetaOperator.IsRegularAt at *
  rw [ThetaOperator.localTaylor_hom Op φ hφ, natTrailingDegree_map_inj φ (RingHom.injective _),
    ThetaOperator.localShift_hom Op φ hφ]
  exact h

end Hom

/-- An orbit of finite singular points: an irreducible factor `m` of `sPoly` over `ℚ`, the number field
`ℚ[t]/(m)`, the multiplicity of `m` in `sPoly`, and the local data at the root `t`: regularity and the
indicial polynomial `c · ∏ (ρ - e_i)` with rational exponents `e_i`.  One root per factor suffices. -/
structure OrbitCert (R : Recurrence ℚ) (m : ℚ[X]) [Fact (Irreducible m)] where
  c : AdjoinRoot m
  exps : Multiset ℚ
  c_ne : c ≠ 0
  reg : R.dual.IsRegularAt (AdjoinRoot.root m)
  fin : R.dual.localIndicial (AdjoinRoot.root m) =
    Polynomial.C c * (exps.map fun e => Polynomial.X - Polynomial.C (algebraMap ℚ (AdjoinRoot m) e)).prod

/-- An orbit certificate packaged with its irreducible polynomial. -/
structure OrbitPack (R : Recurrence ℚ) where
  m : ℚ[X]
  mult : ℕ
  irr : Irreducible m
  cert : @OrbitCert R m ⟨irr⟩

/-- A certificate that `R` is Fuchsian with rational exponents and rational finite singular points. -/
structure SchemeCert (R : Recurrence ℚ) where
  e0 : Multiset ℚ
  a0 : ℚ
  eInf : Multiset ℚ
  aInf : ℚ
  lc : ℚ
  /-- finite singular points: `(x_i, c_i, exponents_i)` -/
  pts : List (ℚ × ℚ × Multiset ℚ)
  /-- finite singular points in number fields: one root per irreducible factor of `sPoly` -/
  orbits : List (OrbitPack R)
  a0_ne : a0 ≠ 0
  aInf_ne : aInf ≠ 0
  lc_ne : lc ≠ 0
  card0 : Multiset.card e0 = R.dual.r
  cardInf : Multiset.card eInf = R.dual.r
  ind0 : R.indicial0 = Polynomial.C a0 * (e0.map fun e => Polynomial.X - Polynomial.C e).prod
  indInf : R.indicialInf = Polynomial.C aInf * (eInf.map fun e => Polynomial.X - Polynomial.C e).prod
  sing : R.sPoly = Polynomial.C lc * (pts.map fun t => Polynomial.X - Polynomial.C t.1).prod *
    (orbits.map fun o => o.m ^ o.mult).prod
  reg : ∀ t ∈ pts, R.dual.IsRegularAt t.1
  fin : ∀ t ∈ pts, t.2.1 ≠ 0 ∧
    R.dual.localIndicial t.1 = Polynomial.C t.2.1 * (t.2.2.map fun e => Polynomial.X - Polynomial.C e).prod

theorem SchemeCert.covers {R : Recurrence ℚ} (cert : SchemeCert R) : R.SchemeCovers := by
  have hsplit : ∀ (c : ℚ) (s : Multiset ℚ), c ≠ 0 →
      (Polynomial.C c * (s.map fun e => Polynomial.X - Polynomial.C e).prod).roots.card =
        (Polynomial.C c * (s.map fun e => Polynomial.X - Polynomial.C e).prod).natDegree := by
    intro c s hc
    rw [Polynomial.roots_C_mul _ hc, Polynomial.natDegree_C_mul hc,
      Polynomial.roots_multiset_prod_X_sub_C, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
  have hdeg : ∀ (c : ℚ) (s : Multiset ℚ), c ≠ 0 →
      (Polynomial.C c * (s.map fun e => Polynomial.X - Polynomial.C e).prod).natDegree =
        Multiset.card s := by
    intro c s hc
    rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
  -- every root of `sPoly` is a rational point of the certificate or a root of an orbit polynomial
  have hfin : ∀ x0 : AlgebraicClosure ℚ, Polynomial.aeval x0 R.sPoly = 0 →
      (∃ t ∈ cert.pts, x0 = algebraMap ℚ (AlgebraicClosure ℚ) t.1) ∨
        ∃ o ∈ cert.orbits, Polynomial.aeval x0 o.m = 0 := by
    intro x0 hx0
    rw [cert.sing] at hx0
    simp only [map_mul, Polynomial.aeval_C] at hx0
    have hlc : algebraMap ℚ (AlgebraicClosure ℚ) cert.lc ≠ 0 := by simpa using cert.lc_ne
    rcases mul_eq_zero.mp hx0 with h12 | h2
    · have h1 := (mul_eq_zero.mp h12).resolve_left hlc
      left
      rw [Polynomial.aeval_def, Polynomial.eval₂_list_prod, List.prod_eq_zero_iff] at h1
      simp only [List.mem_map] at h1
      obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ := h1
      refine ⟨t, ht, ?_⟩
      simp at hy
      exact sub_eq_zero.mp hy
    · right
      rw [Polynomial.aeval_def, Polynomial.eval₂_list_prod, List.prod_eq_zero_iff] at h2
      simp only [List.mem_map] at h2
      obtain ⟨y, ⟨o, ho, rfl⟩, hy⟩ := h2
      refine ⟨o, ho, ?_⟩
      simp only [Polynomial.eval₂_pow] at hy
      rw [Polynomial.aeval_def]
      exact pow_eq_zero_iff'.mp hy |>.1
  -- the local data at every finite singular point
  have hlocal : ∀ x0 : AlgebraicClosure ℚ, Polynomial.aeval x0 R.sPoly = 0 →
      R.dual.IsRegularAt x0 ∧ ∃ (q : ℚ[X]) (c : AlgebraicClosure ℚ), c ≠ 0 ∧
        q.roots.card = q.natDegree ∧
        R.dual.localIndicial x0 = Polynomial.C c * q.map (algebraMap ℚ (AlgebraicClosure ℚ)) := by
    intro x0 hx0
    rcases hfin x0 hx0 with ⟨t, ht, rfl⟩ | ⟨o, ho, hroot⟩
    · obtain ⟨hc, hI⟩ := cert.fin t ht
      refine ⟨R.dual.isRegularAt_map _ (cert.reg t ht),
        (t.2.2.map fun e => Polynomial.X - Polynomial.C e).prod,
        algebraMap ℚ _ t.2.1, by simpa using hc, ?_, ?_⟩
      · rw [Polynomial.roots_multiset_prod_X_sub_C,
          Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
      · rw [ThetaOperator.localIndicial_map, hI, Polynomial.map_mul, Polynomial.map_C]
    · haveI : Fact (Irreducible o.m) := ⟨o.irr⟩
      have hroot' : o.m.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ)) x0 = 0 := hroot
      let φ : AdjoinRoot o.m →+* AlgebraicClosure ℚ :=
        AdjoinRoot.lift (algebraMap ℚ (AlgebraicClosure ℚ)) x0 hroot'
      have hφ : φ (AdjoinRoot.root o.m) = x0 := AdjoinRoot.lift_root hroot'
      have hcompat : ∀ k : ℚ, φ (algebraMap ℚ (AdjoinRoot o.m) k) =
          algebraMap ℚ (AlgebraicClosure ℚ) k := by
        intro k
        rw [eq_ratCast (algebraMap ℚ (AdjoinRoot o.m)) k, eq_ratCast (algebraMap ℚ (AlgebraicClosure ℚ)) k,
          map_ratCast]
      have hreg := R.dual.isRegularAt_hom φ hcompat _ o.cert.reg
      rw [hφ] at hreg
      refine ⟨hreg, (o.cert.exps.map fun e => Polynomial.X - Polynomial.C e).prod,
        φ o.cert.c, by simpa using o.cert.c_ne, ?_, ?_⟩
      · rw [Polynomial.roots_multiset_prod_X_sub_C,
          Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
      · rw [← hφ, ThetaOperator.localIndicial_hom R.dual φ hcompat, o.cert.fin, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_multiset_prod, Multiset.map_map, Polynomial.map_multiset_prod,
          Multiset.map_map]
        congr 2
        apply Multiset.map_congr rfl
        intro e _
        simp
  refine ⟨⟨?_, ?_, fun x0 hx0 => (hlocal x0 hx0).1⟩, ?_, ?_, fun x0 hx0 => (hlocal x0 hx0).2⟩
  · rw [cert.ind0, hdeg _ _ cert.a0_ne, cert.card0]
  · have h1 : R.indicialInf.natDegree = (R.Q R.jmax).natDegree := by
      unfold Recurrence.indicialInf
      rw [Polynomial.natDegree_comp]
      simp
    rw [← h1, cert.indInf, hdeg _ _ cert.aInf_ne, cert.cardInf]
  · rw [cert.ind0]; exact hsplit _ _ cert.a0_ne
  · rw [cert.indInf]; exact hsplit _ _ cert.aInf_ne

end

end CatalanCore.Uniform.Content.Generic.HOL
