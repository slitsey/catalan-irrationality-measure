module

public import CatalanCore.Uniform.Content.Generic.HOL.Dict

@[expose] public section

/-! # Dictionary items D(3), D(8), D(9), D(10), D(12) to the point form (data side; ledger entry C07) -/

namespace CatalanCore.Uniform.Content.Generic.HOL

open CatalanCore.Uniform.Content.Generic.UR

noncomputable section

/-! ### D(3): cosets (multipole sums) -/

/-- Exponents with denominator `q`: one `(kind, multiplicity)` per coset. -/
structure CosetScheme where
  q : ℕ
  cosets : List CosetOrder
  W : ℚ
  C : ℚ
  kappa : List NormPoint := []
  /-- The geometric factor raised to the physical scale in the source weight. -/
  kappaGeom : ℚ := 1

/-- The signed order of a coset entry: a pole of order `o` is `-o`, a zero of order `o` is `o`,
and an absent entry or kind `none` is `0`. -/
def CosetOrder.signed : Option CosetOrder → ℤ
  | some ⟨.pole, o⟩ => -(o : ℤ)
  | some ⟨.zero, o⟩ => (o : ℤ)
  | _ => 0

/-- Condition (RS) of [F1] §1 on the coset data: the signed orders are invariant under
`i ↦ -i mod q`. The reflected presentation of a multipole sum is defined exactly under it. -/
def CosetScheme.Mirror (S : CosetScheme) : Prop :=
  ∀ i < S.q, CosetOrder.signed S.cosets[i]? = CosetOrder.signed S.cosets[(S.q - i) % S.q]?

instance (S : CosetScheme) : Decidable S.Mirror := by unfold CosetScheme.Mirror; infer_instance

/-- The signed multipole sum on `(1/q)ℤ`: the multipole sum with its family read signed
(no reflection). It is the C3 compilation of coset data without (RS). -/
def multipoleSumSigned (q : ℕ) (cosets : List CosetOrder) (W C : ℚ) (kappa : List NormPoint) :
    PointForm :=
  { pairing := .hankel, H := C, norm := kappa
    families := [{ reflection := false, latticeQ := q, cosetProfile := some cosets, span := some W }] }

/-- D(3): the reflected multipole sum under (RS), and the signed multipole sum otherwise. -/
def CosetScheme.compile (S : CosetScheme) : PointForm :=
  if S.Mirror then multipoleSum S.q S.cosets S.W S.C S.kappa
  else multipoleSumSigned S.q S.cosets S.W S.C S.kappa

theorem CosetScheme.compile_of_mirror {S : CosetScheme} (h : S.Mirror) :
    S.compile = multipoleSum S.q S.cosets S.W S.C S.kappa := by
  simp [CosetScheme.compile, h]

theorem CosetScheme.compile_of_not_mirror {S : CosetScheme} (h : ¬ S.Mirror) :
    S.compile = multipoleSumSigned S.q S.cosets S.W S.C S.kappa := by
  simp [CosetScheme.compile, h]

/-- One entry per coset class, positive denominator and span, and a nonzero geometric factor. -/
def CosetScheme.Covers (S : CosetScheme) : Prop :=
  0 < S.q ∧ S.cosets.length = S.q ∧ 0 < S.W ∧ S.kappaGeom ≠ 0

instance (S : CosetScheme) : Decidable S.Covers := by unfold CosetScheme.Covers; infer_instance

/-- The compiled family is reflected exactly under (RS). -/
theorem CosetScheme.compile_family (S : CosetScheme) :
    S.compile.families.map (fun F => (F.reflection, F.latticeQ, F.cosetProfile, F.span)) =
      [(decide S.Mirror, S.q, some S.cosets, some S.W)] ∧ S.compile.H = S.C ∧
      S.compile.pairing = .hankel := by
  by_cases h : S.Mirror
  · rw [CosetScheme.compile_of_mirror h]; simp [multipoleSum, h]
  · rw [CosetScheme.compile_of_not_mirror h]; simp [multipoleSumSigned, h]

/-! ### D(8): umbral kernels -/

/-- The umbral kernel `D_N^r / D_K`: reflected zero run `(0, kN]` of multiplicity `r - 1`, pole run `(kN, kK]`. -/
structure UmbralScheme where
  r : ℕ
  kN : ℚ
  kK : ℚ
  J : ℕ
  H : ℚ
  norm : List NormPoint := []

def UmbralScheme.compile (S : UmbralScheme) : PointForm := umbralKernel S.r S.kN S.kK S.J S.H S.norm

def UmbralScheme.Covers (S : UmbralScheme) : Prop := 1 ≤ S.r ∧ 0 < S.kN ∧ S.kN < S.kK

instance (S : UmbralScheme) : Decidable S.Covers := by unfold UmbralScheme.Covers; infer_instance

theorem UmbralScheme.compile_family (S : UmbralScheme) :
    S.compile.families.map (fun F => (F.segments.map fun g => (g.lo, g.hi, g.order), F.J, F.reflection)) =
      [([(0, S.kN, (S.r : ℤ) - 1), (S.kN, S.kK, -1)], S.J, true)] := rfl

/-! ### D(9): Cauchy / Löwner frames -/

/-- A frame `Σ_j c_j (z + a_j/q_j)^{-m_j}`: terms `(a_j/q_j, m_j, c_j)` and the frame geometry. -/
structure CauchyScheme where
  terms : List (ℚ × ℕ × ℚ)
  geometry : List (String × Param) := []

def CauchyScheme.compile (S : CauchyScheme) : PointForm := cauchyFrame S.terms S.geometry

/-- every pole multiplicity is positive. -/
def CauchyScheme.Covers (S : CauchyScheme) : Prop := ∀ t ∈ S.terms, 0 < t.2.1

instance (S : CauchyScheme) : Decidable S.Covers := by unfold CauchyScheme.Covers; infer_instance

theorem CauchyScheme.compile_pairing (S : CauchyScheme) :
    S.compile.pairing = .cauchy ∧ S.compile.families.length = S.terms.length := by
  refine ⟨rfl, ?_⟩
  simp [CauchyScheme.compile, cauchyFrame]

/-! ### D(10): weighted character tails -/

structure TailScheme where
  N : ℕ
  s : ℕ
  χ : CharData
  start : ℚ

def TailScheme.compile (S : TailScheme) : PointForm := characterTail S.N S.s S.χ S.start

def TailScheme.Covers (S : TailScheme) : Prop := 0 < S.N ∧ 0 < S.s ∧ S.χ.modulus = S.N

instance (S : TailScheme) : Decidable S.Covers := by unfold TailScheme.Covers; infer_instance

/-! ### D(12): moment functionals `x^{t₀}` on `[e₀, e₁]` -/

def MomentScheme.compile (d : MomentData) : PointForm := momentFunctional d

def MomentScheme.Covers (d : MomentData) : Prop := d.e0 < d.e1

instance (d : MomentData) : Decidable (MomentScheme.Covers d) := by
  unfold MomentScheme.Covers; infer_instance

theorem MomentScheme.compile_endpoints (d : MomentData) :
    (MomentScheme.compile d).endpoints = [.moment d] ∧ (MomentScheme.compile d).pairing = .moment := ⟨rfl, rfl⟩

end

end CatalanCore.Uniform.Content.Generic.HOL
