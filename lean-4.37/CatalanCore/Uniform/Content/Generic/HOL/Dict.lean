module

public import CatalanCore.Uniform.Content.Generic.HOL.Hyper
public import CatalanCore.Uniform.Content.Generic.UR.PointForm

@[expose] public section

/-!
# The dictionary from exponent data to the point form, data side (ledger entry C07)

Lemma D(1)-D(7) of `N9-CONTENT-UNIVERSAL-HOLONOMIC-2026-11-24` §2.1 for a *split* weight (a product of
integer-spaced Gamma runs, with twist, start, reflection, centre order and jet order): the data of
`readoff/universal/hol.py` (`_factors_to_runs`, `rebuild_design`) go to a `UR.PointForm`.  This module
claims nothing about the form `ℒ_𝒫`; it fixes the data and proves the exponent/profile bookkeeping.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open CatalanCore.Uniform.Content.Generic.UR

noncomputable section

/-! ### D(2): integer runs and the telescoping identity -/

section Run

variable {K : Type*} [Field K]

/-- The run `u_k = ∏_{m<L} (k + b + m) = Γ(k+b+L)/Γ(k+b)`. -/
def runTerm (b : K) (L : ℕ) (k : ℕ) : K := ∏ m ∈ Finset.range L, ((k : K) + b + m)

/-- **D(2) (telescoping).**  `(k + b) u_{k+1} = (k + b + L) u_k`: the run is the order-1 term with
exponent pair `(b + L at ∞, 1 - b at 0)`. -/
theorem runTerm_ratio (b : K) (L k : ℕ) :
    ((k : K) + b) * runTerm b L (k + 1) = ((k : K) + b + L) * runTerm b L k := by
  induction L with
  | zero => simp [runTerm]
  | succ L ih =>
    unfold runTerm at ih ⊢
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    push_cast at ih ⊢
    calc ((k : K) + b) * ((∏ m ∈ Finset.range L, ((k : K) + 1 + b + m)) * ((k : K) + 1 + b + L))
        = (((k : K) + b) * ∏ m ∈ Finset.range L, ((k : K) + 1 + b + m)) * ((k : K) + 1 + b + L) := by ring
      _ = (((k : K) + b + L) * ∏ m ∈ Finset.range L, ((k : K) + b + m)) * ((k : K) + 1 + b + L) := by rw [ih]
      _ = _ := by ring

/-- The order-1 data of a run: `α = {b + L}`, `β = {b}`, `Z = 1`. -/
def runData (b : K) (L : ℕ) : HGData K where
  alpha := {b + L}
  beta := {b}
  Z := 1

/-- The run solves the recurrence of its order-1 data, whose exponents are `{1 - b}` at 0 and
`{b + L}` at ∞. -/
theorem runTerm_solves (b : K) (L : ℕ) : (runData b L).recur.Solves (runTerm b L) := by
  apply HGData.solves
  intro k
  have := runTerm_ratio b L k
  simp only [runData, HGData.A, HGData.B, Multiset.map_singleton, Multiset.prod_singleton,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, one_mul]
  linear_combination this

theorem runData_exps (b : K) (L : ℕ) :
    (runData b L).recur.exps0 = {1 - b} ∧ (runData b L).recur.expsInf = {b + L} := by
  refine ⟨?_, ?_⟩
  · rw [HGData.exps0]; simp [runData]
  · rw [HGData.expsInf _ (by simp [runData])]; simp [runData]

end Run

/-! ### The split description and its point form -/

/-- A Gamma factor `[Γ(k + a₀ n + 1)/Γ(k + b₀ n + 1)]^mult` (unit offsets; slopes in units of `n`). -/
structure GammaFactor where
  a0 : ℚ
  b0 : ℚ
  mult : ℕ

/-- D(2): the node run of the factor: the zero run `(b₀, a₀]` if `a₀ > b₀`, else the pole run `(a₀, b₀]`. -/
def GammaFactor.segment (f : GammaFactor) : Segment :=
  if f.b0 < f.a0 then ⟨f.b0, f.a0, (f.mult : ℤ)⟩ else ⟨f.a0, f.b0, -(f.mult : ℤ)⟩

/-- A split holonomic description (Lemma D(2), D(4)-D(7)): Gamma runs, twist, start, reflection,
centre order, jet order, block size and normaliser. -/
structure SplitScheme where
  factors : List GammaFactor
  twist : Option Coef := none
  start : Option ℚ := none
  reflection : Bool := false
  centerOrder : Option ℤ := none
  J : ℕ := 0
  coset : ℚ := 0
  H : ℚ := 1
  norm : List NormPoint := []

/-- The node family of a split description. -/
def SplitScheme.family (S : SplitScheme) : NodeFamily where
  segments := S.factors.map GammaFactor.segment
  J := S.J
  reflection := S.reflection
  coset := S.coset
  start := S.start
  twist := S.twist
  centerOrder := S.centerOrder

/-- **The compiled point form** of a split description (the native route of `compile_hol`). -/
def SplitScheme.compile (S : SplitScheme) : PointForm where
  pairing := .hankel
  H := S.H
  families := [S.family]
  norm := S.norm
  z0 := S.twist

/-- **The guard `Covers`** for split descriptions: every factor is a genuine run (positive
multiplicity, distinct slopes).  Decidable. -/
def SplitScheme.Covers (S : SplitScheme) : Prop :=
  ∀ f ∈ S.factors, 0 < f.mult ∧ f.a0 ≠ f.b0

instance (S : SplitScheme) : Decidable S.Covers := by unfold SplitScheme.Covers; infer_instance

/-- The signed order contributed by a factor at `y`. -/
def GammaFactor.signedOrder (f : GammaFactor) (y : ℚ) : ℤ :=
  if f.b0 < f.a0 then (if f.b0 < y ∧ y ≤ f.a0 then (f.mult : ℤ) else 0)
  else (if f.a0 < y ∧ y ≤ f.b0 then -(f.mult : ℤ) else 0)

theorem list_sum_sub {α : Type*} (l : List α) (f g : α → ℤ) :
    (l.map f).sum - (l.map g).sum = (l.map fun x => f x - g x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring

/-- **D(2), the profile**: the net order of the compiled family at `y` is the sum of the runs' orders. -/
theorem SplitScheme.profile_eq (S : SplitScheme) (hS : S.Covers) (y : ℚ) :
    S.family.profile y = (S.factors.map fun f => f.signedOrder y).sum := by
  unfold NodeFamily.profile NodeFamily.zprof NodeFamily.pprof SplitScheme.family
  simp only [List.map_map]
  refine (list_sum_sub _ _ _).trans ?_
  congr 1
  apply List.map_congr_left
  intro f hf
  obtain ⟨hm, hne⟩ := hS f hf
  simp only [Function.comp, GammaFactor.segment, GammaFactor.signedOrder]
  by_cases h : f.b0 < f.a0
  · simp [h]
    split_ifs <;> simp_all <;> omega
  · simp [h]
    split_ifs <;> simp_all <;> omega

/-- D(4)-D(7) bookkeeping: the compiled form reads the data off the description. -/
theorem SplitScheme.compile_families (S : SplitScheme) :
    S.compile.families = [S.family] ∧ S.compile.pairing = .hankel ∧ S.compile.H = S.H ∧
      S.family.twist = S.twist ∧ S.family.start = S.start ∧ S.family.reflection = S.reflection ∧
      S.family.J = S.J ∧ S.family.centerOrder = S.centerOrder :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

end CatalanCore.Uniform.Content.Generic.HOL
