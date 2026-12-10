module

public import CatalanCore.Uniform.Content.Generic.UR.RepresentationsGamma
public import CatalanCore.Uniform.Content.Generic.HOL.Reflect
public import CatalanCore.Uniform.Content.Generic.HOL.Orient

@[expose] public section

/-!
# The Gamma dictionary for every `EndPoint.gamma` shape (ledger entry C01 / HOL(a) coverage)

`HOL/Dict` compiles split descriptions `∏ [Γ(k + a₀n + 1)/Γ(k + b₀n + 1)]^mult`.  A `GammaData` endpoint of the
point form (S4) is more general: Gamma points `Γ(t + A_j)` / `Γ(t + B_j)` with positions `A_j` **affine** in the
scale `n` and the design parameters (so the constant offset is arbitrary, e.g. `Γ(t + h)`), multiplicities,
a start, a derivative order `r` (the summand `(1/r!)(−d/dt)^r ∏ Γ(t+A_j)/Γ(t+B_j)`), a twist, and the scalar
data `N_form`, `N_inv`, lemma denominators.

At a scale `n` and a value `par` of the parameters the positions are numbers; when they are integers (`Integral`)
and numerators and denominators are equally many (`LenEq`) the summand is a rational function (a product of
runs), and it **is** the run product of any pairing of numerators with denominators:
`Γ(t + A)/Γ(t + B) = Γ(t + (A−1) + 1)/Γ(t + (B−1) + 1)` is the run of `GammaFactor ⟨(A−1)/n, (B−1)/n, 1⟩`.
So the constant offset is absorbed into the position, the derivative order is the jet order `J = r` of the node
family (HOL(a)'s `form_correct_ofFamily`, any jet order), and the pairing is immaterial (`UR/RepresentationsGamma`).

* `GammaData.split n par D` — the split description of the endpoint;
* `GammaData.form_correct` — the construction of the node family equals the form of the endpoint's family
  (Lemma HOL(a) for every shape), and `GammaData.weight_eq` — its weight is the product of the Gamma runs;
* `GammaData.constructionForm_perm` — **G-a(1) for every Gamma endpoint**: permuting the Gamma points does not
  change the construction form; `GammaData.permuteRep` — the `Representation` of kind `.orbit`;
* the scalars `nFormVal`, `nInvVal`, `lemmaDenVal` and `GammaData.Q` (`Q = N_form · S`), with
  `Q_perm : Q D = (N_form D / N_form D') · Q D'`.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL

noncomputable section

/-! ### Evaluation of the affine data -/

/-- The value of an affine expression at the scale `n` and the parameters `par`. -/
def AffExpr.evalAt (n : ℕ) (par : String → ℚ) (a : AffExpr) : ℚ :=
  a.const + (a.lin.map fun x => x.2 * (if x.1 = "n" then (n : ℚ) else par x.1)).sum

def GammaSide.isNum : GammaSide → Bool
  | .num => true
  | .den => false

/-- The integer positions (with multiplicity) of the numerator (`num = true`) or denominator Gamma points. -/
def GammaData.expandAt (n : ℕ) (par : String → ℚ) (D : GammaData) (num : Bool) : List ℤ :=
  D.gammas.flatMap fun g =>
    if g.side.isNum = num then List.replicate g.mult ⌊g.pos.evalAt n par⌋ else []

/-- The guard of the dictionary (the kind split): every position is an integer (the reader's lattice point `e`),
numerators and denominators are equally many (the summand `∏ Γ(t + A_j)/Γ(t + B_j)` is then a rational function;
otherwise it is a non-rational hypergeometric term, `pRec`/`HGData`), and an endpoint with two-variable Euler
fibres (`euler2`, Lemma C8′, the move data of G-a(4)) carries its fibre summand `gammas` (an endpoint with
`euler2 ≠ []` and no summand is the Euler *double integral* itself: no formal construction kind, see NOTES). -/
def GammaData.Covers (n : ℕ) (par : String → ℚ) (D : GammaData) : Prop :=
  (∀ g ∈ D.gammas, (g.pos.evalAt n par).den = 1) ∧
    (D.expandAt n par true).length = (D.expandAt n par false).length ∧ (D.euler2 = [] ∨ D.gammas ≠ [])

/-- The pairs `(A, B)` of the numerators with the denominators in listed order; the trivial pairs `A = B`
(factor `1`) are dropped. -/
def GammaData.pairsAt (n : ℕ) (par : String → ℚ) (D : GammaData) : List (ℤ × ℤ) :=
  ((D.expandAt n par true).zip (D.expandAt n par false)).filter fun p => p.1 != p.2

/-- The Gamma runs of the endpoint: `Γ(t + A)/Γ(t + B) = Γ(t + (A−1) + 1)/Γ(t + (B−1) + 1)`. -/
def GammaData.factorsAt (n : ℕ) (par : String → ℚ) (D : GammaData) : List GammaFactor :=
  (D.pairsAt n par).map fun p => ⟨((p.1 : ℚ) - 1) / n, ((p.2 : ℚ) - 1) / n, 1⟩

/-- **The split description of a Gamma endpoint**: runs, twist, start `k₀ = s` (`A₀ = (s − 1)/n`), jet order
`J = r`. -/
def GammaData.split (n : ℕ) (par : String → ℚ) (D : GammaData) : SplitScheme where
  factors := D.factorsAt n par
  twist := D.twist
  start := some ((D.start.evalAt n par - 1) / n)
  J := D.order

/-! ### The signed order of the runs depends on the multisets of numerators and denominators only -/

/-- The indicator `[y ≤ (A − 1)/n]`. -/
def chiAt (n : ℕ) (y : ℚ) (A : ℤ) : ℤ := if y ≤ ((A : ℚ) - 1) / n then 1 else 0

lemma signed_pair (n : ℕ) (A B : ℤ) (y : ℚ) :
    (⟨((A : ℚ) - 1) / n, ((B : ℚ) - 1) / n, 1⟩ : GammaFactor).signedOrder y = chiAt n y A - chiAt n y B := by
  rw [GammaFactor.signedOrder_eq]
  simp [chiAt]

lemma sum_zip_sub {α β : Type*} (f : α → ℤ) (g : β → ℤ) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      ((l1.zip l2).map fun p => f p.1 - g p.2).sum = (l1.map f).sum - (l2.map g).sum
  | [], [], _ => by simp
  | a :: l1, b :: l2, h => by
    have h' : l1.length = l2.length := by simpa using h
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [sum_zip_sub f g l1 l2 h']
    ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma sum_filter_zero {α : Type*} (l : List α) (p : α → Bool) (f : α → ℤ)
    (h : ∀ x ∈ l, p x = false → f x = 0) : ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hp : p a = true
    · simp [List.filter_cons, hp, ih']
    · have hp' : p a = false := by simpa using hp
      have := h a (List.mem_cons_self) hp'
      simp [List.filter_cons, hp', this, ih']

/-- The total signed order of the endpoint's runs: numerators minus denominators. -/
theorem GammaData.factors_sum (n : ℕ) (par : String → ℚ) (D : GammaData)
    (hlen : (D.expandAt n par true).length = (D.expandAt n par false).length) (y : ℚ) :
    ((D.factorsAt n par).map fun f => f.signedOrder y).sum =
      ((D.expandAt n par true).map (chiAt n y)).sum - ((D.expandAt n par false).map (chiAt n y)).sum := by
  unfold GammaData.factorsAt GammaData.pairsAt
  rw [List.map_map]
  have e : ((fun f : GammaFactor => f.signedOrder y) ∘ fun p : ℤ × ℤ =>
      (⟨((p.1 : ℚ) - 1) / n, ((p.2 : ℚ) - 1) / n, 1⟩ : GammaFactor)) =
      fun p => chiAt n y p.1 - chiAt n y p.2 := by
    funext p
    exact signed_pair n p.1 p.2 y
  rw [e, sum_filter_zero _ _ _ (fun p _ hp => by
    have : p.1 = p.2 := by simpa using hp
    simp [this]), sum_zip_sub _ _ _ _ hlen]

/-! ### Correctness of the construction (HOL(a)) for every Gamma endpoint -/

theorem GammaData.split_family_J (n : ℕ) (par : String → ℚ) (D : GammaData) :
    (D.split n par).family.J = D.order := rfl

theorem GammaData.split_covers {n : ℕ} (hn : 0 < n) (par : String → ℚ) (D : GammaData) :
    (D.split n par).Covers := by
  intro f hf
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
  refine ⟨Nat.one_pos, ?_⟩
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hne : p.1 ≠ p.2 := by
    have := (List.mem_filter.mp hp).2
    simpa using this
  intro h
  apply hne
  have h2 := (div_left_inj' hn').mp h
  exact_mod_cast (by linarith : (p.1 : ℚ) = p.2)

/-- **Lemma HOL(a) for every Gamma endpoint**: the construction (partial fractions of `g R` at the poles with
the jet weights `J = r`, twist, start `s`, constants `Ω`, and `Λ_c` on the polynomial part) equals the form of
the endpoint's node family: `ℒ_𝒫 ∘ polyGerms + ℒ_∞`. -/
theorem GammaData.form_correct {K : Type*} [Field K] [CharZero K] (n : ℕ) (par : String → ℚ) (D : GammaData)
    (Ω : ℤ → ℕ → K) (kind : InfKind K) (g : Polynomial K) :
    ((NodeData.ofFamily (D.split n par).family n K Ω).construction (Conf.ofFamily (D.split n par).family n)
        kind).form g = (D.split n par).family.constructionForm n Ω kind g := by
  rw [form_correct_ofFamily]
  unfold NodeFamily.constructionForm NodeFamily.famConf
  have hr : (D.split n par).family.reflection = false := rfl
  simp [hr, PolyForm.ofGerms]

/-- **The weight of the construction is the product of the Gamma runs** (the orientation `t = k`: each run is
`Γ(t + A)/Γ(t + B)`). -/
theorem GammaData.weight_eq {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) (par : String → ℚ) (D : GammaData) :
    wtRF K (Conf.ofFamily (D.split n par).family n).pts (Conf.ofFamily (D.split n par).family n).ord =
      ((D.factorsAt n par).map (GammaFactor.rf K n)).prod :=
  SplitScheme.wtRF_eq (D.split n par) (D.split_covers hn par) hn

/-- The run of a pair is `∏_{m = B}^{A−1} (X + m) = Γ(X + A)/Γ(X + B)` evaluated at `t = k`. -/
theorem pair_run_eval {K : Type*} [Field K] (A B : ℤ) (k : ℕ) :
    (runPoly K (B - 1) (A - 1)).eval (k : K) = runTerm ((B : K)) (A - B).toNat k := by
  have h := runTerm_eq_eval (K := K) (B - 1) (A - 1) k
  have e1 : (((B - 1 : ℤ) : K) + 1) = (B : K) := by push_cast; ring
  have e2 : (A - 1 - (B - 1)) = A - B := by ring
  rw [e1, e2] at h
  exact h.symm

/-! ### G-a(1) for every Gamma endpoint -/

/-- **Permuting the Gamma points does not change the construction form.**  `D'` has a permuted list of Gamma
points (the numerators among themselves and the denominators among themselves, arbitrary re-pairing) and the
same order, start and twist; its normalisers may differ. -/
theorem GammaData.constructionForm_perm {K : Type*} [Field K] (n : ℕ) (par : String → ℚ) (D D' : GammaData)
    (hperm : D'.gammas.Perm D.gammas) (hord : D'.order = D.order) (hstart : D'.start = D.start)
    (htw : D'.twist = D.twist) (hlen : (D.expandAt n par true).length = (D.expandAt n par false).length)
    (Ω : ℤ → ℕ → K) (kind : InfKind K) :
    (D'.split n par).family.constructionForm n Ω kind = (D.split n par).family.constructionForm n Ω kind := by
  have hs : D'.split n par = (D.split n par).withFactors (D'.factorsAt n par) := by
    simp [GammaData.split, SplitScheme.withFactors, hord, hstart, htw]
  rw [hs]
  refine (D.split n par).constructionForm_of_runs _ (fun y => ?_) n Ω kind
  have hpn : (D'.expandAt n par true).Perm (D.expandAt n par true) := by
    unfold GammaData.expandAt
    exact hperm.flatMap_right _
  have hpd : (D'.expandAt n par false).Perm (D.expandAt n par false) := by
    unfold GammaData.expandAt
    exact hperm.flatMap_right _
  have hlen' : (D'.expandAt n par true).length = (D'.expandAt n par false).length := by
    rw [hpn.length_eq, hpd.length_eq]; exact hlen
  show (((D'.factorsAt n par).map fun f => f.signedOrder y).sum =
    ((D.factorsAt n par).map fun f => f.signedOrder y).sum)
  rw [GammaData.factors_sum n par D' hlen', GammaData.factors_sum n par D hlen,
    (hpn.map _).sum_eq, (hpd.map _).sum_eq]

/-! ### Scalars: `N_form`, `N_inv`, lemma denominators -/

/-- The value of a factorial term `(ℓ)!^power` (`ℓ` affine, evaluated and floored). -/
def FactorialTerm.valAt (n : ℕ) (par : String → ℚ) (t : FactorialTerm) : ℚ :=
  ((⌊t.arg.evalAt n par⌋.toNat).factorial : ℚ) ^ t.power

def factorialProd (n : ℕ) (par : String → ℚ) (l : List FactorialTerm) : ℚ :=
  (l.map (FactorialTerm.valAt n par)).prod

def GammaData.nFormVal (n : ℕ) (par : String → ℚ) (D : GammaData) : ℚ := factorialProd n par D.nForm
def GammaData.nInvVal (n : ℕ) (par : String → ℚ) (D : GammaData) : ℚ := factorialProd n par D.nInv
def GammaData.lemmaDenVal (n : ℕ) (par : String → ℚ) (D : GammaData) : ℚ := factorialProd n par D.lemmaDen

lemma FactorialTerm.valAt_ne_zero (n : ℕ) (par : String → ℚ) (t : FactorialTerm) : t.valAt n par ≠ 0 := by
  unfold FactorialTerm.valAt
  exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

lemma factorialProd_ne_zero (n : ℕ) (par : String → ℚ) (l : List FactorialTerm) :
    factorialProd n par l ≠ 0 := by
  induction l with
  | nil => simp [factorialProd]
  | cons a l ih =>
    simp only [factorialProd, List.map_cons, List.prod_cons] at ih ⊢
    exact mul_ne_zero (FactorialTerm.valAt_ne_zero n par a) ih

lemma GammaData.nFormVal_ne_zero (n : ℕ) (par : String → ℚ) (D : GammaData) : D.nFormVal n par ≠ 0 :=
  factorialProd_ne_zero n par D.nForm

/-- **The quantity of the construction**: `Q = N_form · S`, the form of the endpoint's family times the
normaliser. -/
def GammaData.Q {K : Type*} [Field K] (n : ℕ) (par : String → ℚ) (D : GammaData) (Ω : ℤ → ℕ → K)
    (kind : InfKind K) : PolyForm K :=
  ((D.nFormVal n par : ℚ) : K) • (D.split n par).family.constructionForm n Ω kind

/-- The scalar of a permutation representation: `r_g = N_form(e)/N_form(ge)`. -/
def GammaData.permScalar (par : String → ℚ) (D D' : GammaData) (n : ℕ) : ℚ :=
  D.nFormVal n par / D'.nFormVal n par

/-- **`Q = r_g · Q_g` for a permutation of the Gamma points**, as an identity of construction forms (A3: the
free constants are indeterminates, so this is coefficientwise). -/
theorem GammaData.Q_perm {K : Type*} [Field K] [CharZero K] (n : ℕ) (par : String → ℚ) (D D' : GammaData)
    (hperm : D'.gammas.Perm D.gammas) (hord : D'.order = D.order) (hstart : D'.start = D.start)
    (htw : D'.twist = D.twist) (hlen : (D.expandAt n par true).length = (D.expandAt n par false).length)
    (Ω : ℤ → ℕ → K) (kind : InfKind K) :
    D.Q n par Ω kind = ((D.permScalar par D' n : ℚ) : K) • D'.Q n par Ω kind := by
  unfold GammaData.Q
  rw [GammaData.constructionForm_perm n par D D' hperm hord hstart htw hlen Ω kind, smul_smul,
    GammaData.permScalar, ← Rat.cast_mul, div_mul_cancel₀ _ (D'.nFormVal_ne_zero n par)]

/-- **The orbit representation of a permutation of the Gamma points** of a Gamma summand point form. -/
def GammaData.permuteRep (par : String → ℚ) (D D' : GammaData) : Representation (gammaSummand D) where
  kind := .orbit
  image := gammaSummand D'
  scalar := D.permScalar par D'

end

end CatalanCore.Uniform.Content.Generic.UR
