module

public import CatalanCore.Uniform.Decay.Machine.Period
public import CatalanCore.Uniform.Decay.Machine.Eval.Route
public import CatalanCore.Uniform.Decay.Machine.Eval.Pi
public import CatalanCore.Uniform.Decay.Machine.Eval.FixedLog
public import CatalanCore.Uniform.Decay.Machine.Eval.Poly

@[expose] public section

/-!# DF05 proof wave, group D (pw-assemble-3): the algebraic, logarithmic and `π` parts of a row

Everything here is independent of the route: the real and imaginary parts of a ball as rational intervals,
the logarithm term enclosure, the sum of enclosures, and the partial derivatives of a row WITHOUT period
terms (`value = algebraic + Σ c log e + π-term`) by the formal derivative `dPoly`.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormDifferential ClosedFormComponent ClosedFormComplexPolynomial
   ClosedFormScalarExpr)
open CatalanCore.Uniform.Decay.Machine.Eval

/-! ## Balls to real intervals -/

/-- The real part of a ball as a rational interval. -/
def fballReInterval (S : ℕ) (b : FBall) : RatInterval :=
  ⟨((b.re : ℚ) - b.rad) / S, ((b.re : ℚ) + b.rad) / S⟩

def fballImInterval (S : ℕ) (b : FBall) : RatInterval :=
  ⟨((b.im : ℚ) - b.rad) / S, ((b.im : ℚ) + b.rad) / S⟩

theorem fballReInterval_sound {S : ℕ} (hS : 0 < S) {b : FBall} {z : ℂ} (hz : b.Contains S z) :
    (fballReInterval S b).Contains z.re := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 := (Complex.abs_re_le_norm (z - b.cen S)).trans hz
  simp only [Complex.sub_re, FBall.cen_re] at h1
  rw [abs_le] at h1
  unfold fballReInterval RatInterval.Contains
  push_cast
  rw [sub_div, add_div]
  constructor <;> linarith [h1.1, h1.2]

theorem fballImInterval_sound {S : ℕ} (hS : 0 < S) {b : FBall} {z : ℂ} (hz : b.Contains S z) :
    (fballImInterval S b).Contains z.im := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 := (Complex.abs_im_le_norm (z - b.cen S)).trans hz
  simp only [Complex.sub_im, FBall.cen_im] at h1
  rw [abs_le] at h1
  unfold fballImInterval RatInterval.Contains
  push_cast
  rw [sub_div, add_div]
  constructor <;> linarith [h1.1, h1.2]

/-- A logarithm term `c · log (e x)` as an interval, through the ball logarithm. -/
def logTermEnclosure? {n : ℕ} (st : Settings) (b : CertifiedParameters n) (l : ℚ × ClosedFormScalarExpr n) :
    Option RatInterval :=
  let S := scaleOf st.bits
  (FBall.log? S st.newtonIters st.taylorTerms (evalScalarBall S (b.toBalls S) l.2)).map fun lg =>
    RatInterval.scale l.1 (fballReInterval S lg)

theorem logTermEnclosure?_sound {n : ℕ} (st : Settings) (b : CertifiedParameters n)
    (l : ℚ × ClosedFormScalarExpr n) {I : RatInterval} (h : logTermEnclosure? st b l = some I)
    {x : Fin n → ℝ} (hx : b.Mem x) (hpos : 0 < sturmScalarValue x l.2) :
    I.Contains ((l.1 : ℝ) * Real.log (sturmScalarValue x l.2)) := by
  have hS := scaleOf_pos st.bits
  unfold logTermEnclosure? at h
  dsimp only at h
  rcases hlg : FBall.log? (scaleOf st.bits) st.newtonIters st.taylorTerms
      (evalScalarBall (scaleOf st.bits) (b.toBalls (scaleOf st.bits)) l.2) with _ | lg
  · rw [hlg] at h; simp at h
  · rw [hlg] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have hb := evalScalarBall_sound hS (CertifiedParameters.toBalls_contains hS hx) l.2
    obtain ⟨-, hl⟩ := FBall.log?_sound hS hb hlg
    have := fballReInterval_sound hS hl
    rw [Complex.log_ofReal_re] at this
    exact RatInterval.contains_scale this l.1

/-- The `π` term `c · π` as an interval. -/
theorem piTerm_sound {S : ℕ} (hS : 0 < S) (k N : ℕ) (c : ℚ) :
    (RatInterval.scale c (fballReInterval S (piBall S k N))).Contains ((c : ℝ) * Real.pi) := by
  have h := fballReInterval_sound hS (piBall_sound hS k N)
  rw [Complex.ofReal_re] at h
  exact RatInterval.contains_scale h c

/-! ## Sums of enclosures -/

theorem foldl_add_contains {α : Type*} (P : List α) (f : α → Option RatInterval) (g : α → ℝ)
    (hf : ∀ a ∈ P, ∀ I, f a = some I → I.Contains (g a)) (hall : (P.map f).all Option.isSome = true) :
    ∀ {A : RatInterval} {v : ℝ}, A.Contains v →
      (((P.map f).filterMap id).foldl RatInterval.add A).Contains (v + (P.map g).sum) := by
  induction P with
  | nil => intro A v hA; simpa using hA
  | cons a rest ih =>
    intro A v hA
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨h1, h2⟩ := hall
    rcases hfa : f a with _ | I
    · rw [hfa] at h1; simp at h1
    · have hI := hf a (List.mem_cons_self ..) I hfa
      simp only [List.map_cons, hfa, List.filterMap_cons, id, List.foldl_cons, List.sum_cons]
      have := ih (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')) (by simpa using h2)
        (RatInterval.contains_add hA hI)
      rw [show v + (g a + (rest.map g).sum) = (v + g a) + (rest.map g).sum by ring]
      exact this

theorem foldl_add_contains_list (L : List RatInterval) (V : List ℝ)
    (h : List.Forall₂ (fun I v => I.Contains v) L V) :
    ∀ {A : RatInterval} {v : ℝ}, A.Contains v → (L.foldl RatInterval.add A).Contains (v + V.sum) := by
  induction h with
  | nil => intro A v hA; simpa using hA
  | cons hh _ ih =>
    intro A v hA
    simp only [List.foldl_cons, List.sum_cons]
    rw [← add_assoc]
    exact ih (RatInterval.contains_add hA hh)

/-! ## Reciprocal of a strictly positive interval -/

def ratInvPos (I : RatInterval) : RatInterval := ⟨1 / I.hi, 1 / I.lo⟩

theorem contains_ratInvPos {I : RatInterval} {x : ℝ} (hI : I.strictPositive = true)
    (hx : I.Contains x) : (ratInvPos I).Contains x⁻¹ := by
  have hlo : (0 : ℚ) < I.lo := of_decide_eq_true hI
  have hlo' : (0 : ℝ) < I.lo := by exact_mod_cast hlo
  have hx0 : 0 < x := hlo'.trans_le hx.1
  have hhi : (0 : ℝ) < I.hi := hx0.trans_le hx.2
  unfold ratInvPos RatInterval.Contains
  push_cast
  constructor
  · rw [one_div]; exact inv_anti₀ hx0 hx.2
  · rw [one_div]; exact inv_anti₀ hlo' hx.1

/-! ## The derivative of a scalar closed form along a coordinate -/

section deriv
variable {n : ℕ}

theorem evalMonomial_update_R (j : Fin n) (value : Fin n → ℝ) (w : ℝ) (t : CandidateMonomial (Fin n)) :
    CandidatePolynomial.evalMonomial (Rat.castHom ℝ) (Function.update value j w) t =
      (t.coeff : ℝ) * (w ^ t.powers j * ∏ i ∈ Finset.univ.erase j, value i ^ t.powers i) := by
  unfold CandidatePolynomial.evalMonomial
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 2
  · simp
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem evalMonomial_dMonomial_R (j : Fin n) (value : Fin n → ℝ) (w : ℝ) (t : CandidateMonomial (Fin n)) :
    CandidatePolynomial.evalMonomial (Rat.castHom ℝ) (Function.update value j w)
        (ClosedFormComplexPolynomial.dMonomial j t) =
      (t.coeff : ℝ) * ((t.powers j : ℝ) * (w ^ (t.powers j - 1) *
        ∏ i ∈ Finset.univ.erase j, value i ^ t.powers i)) := by
  rw [evalMonomial_update_R]
  simp only [ClosedFormComplexPolynomial.dMonomial, Function.update_self]
  have : ∏ i ∈ Finset.univ.erase j, value i ^ (Function.update t.powers j (t.powers j - 1)) i =
      ∏ i ∈ Finset.univ.erase j, value i ^ t.powers i :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this]
  push_cast
  ring

theorem hasDerivAt_evalMonomial_R (j : Fin n) (value : Fin n → ℝ) (u : ℝ) (t : CandidateMonomial (Fin n)) :
    HasDerivAt (fun w => CandidatePolynomial.evalMonomial (Rat.castHom ℝ) (Function.update value j w) t)
      (CandidatePolynomial.evalMonomial (Rat.castHom ℝ) (Function.update value j u)
        (ClosedFormComplexPolynomial.dMonomial j t)) u := by
  have hfun : (fun w => CandidatePolynomial.evalMonomial (Rat.castHom ℝ)
      (Function.update value j w) t) = fun w => (t.coeff : ℝ) *
        (w ^ t.powers j * ∏ i ∈ Finset.univ.erase j, value i ^ t.powers i) :=
    funext fun w => evalMonomial_update_R j value w t
  rw [hfun, evalMonomial_dMonomial_R]
  have h := (((hasDerivAt_pow (t.powers j) u).mul_const
    (∏ i ∈ Finset.univ.erase j, value i ^ t.powers i)).const_mul (t.coeff : ℝ))
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_sturm_update (j : Fin n) (x : Fin n → ℝ) (p : ClosedFormScalarExpr n) :
    HasDerivAt (fun w => sturmScalarValue (Function.update x j w) p)
      (sturmScalarValue x (ClosedFormComplexPolynomial.dPoly j p)) (x j) := by
  have hx : Function.update x j (x j) = x := Function.update_eq_self j x
  induction p with
  | nil => simpa [sturmScalarValue, CandidatePolynomial.eval, ClosedFormComplexPolynomial.dPoly]
      using hasDerivAt_const (x j) (0 : ℝ)
  | cons t p ih =>
    have h1 := hasDerivAt_evalMonomial_R j x (x j) t
    rw [hx] at h1
    have h2 := h1.add ih
    have e1 : (fun w => sturmScalarValue (Function.update x j w) (t :: p)) =
        (fun w => CandidatePolynomial.evalMonomial (Rat.castHom ℝ) (Function.update x j w) t) +
          (fun w => sturmScalarValue (Function.update x j w) p) := by
      funext w
      simp [sturmScalarValue, CandidatePolynomial.eval]
    have e2 : sturmScalarValue x (ClosedFormComplexPolynomial.dPoly j (t :: p)) =
        CandidatePolynomial.evalMonomial (Rat.castHom ℝ) x (ClosedFormComplexPolynomial.dMonomial j t) +
          sturmScalarValue x (ClosedFormComplexPolynomial.dPoly j p) := by
      simp [sturmScalarValue, CandidatePolynomial.eval, ClosedFormComplexPolynomial.dPoly]
    rw [e1, e2]
    exact h2

theorem hasDerivAt_logSum_update (j : Fin n) (x : Fin n → ℝ) (L : List (ℚ × SturmScalarExpr n))
    (h : ∀ l ∈ L, 0 < sturmScalarValue x l.2) :
    HasDerivAt (fun w => (L.map fun l => (l.1 : ℝ) * Real.log (sturmScalarValue (Function.update x j w) l.2)).sum)
      ((L.map fun l => (l.1 : ℝ) *
        (sturmScalarValue x (ClosedFormComplexPolynomial.dPoly j l.2) / sturmScalarValue x l.2)).sum) (x j) := by
  induction L with
  | nil => simpa using hasDerivAt_const (x j) (0 : ℝ)
  | cons l rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hl := h l (List.mem_cons_self ..)
    have hx : Function.update x j (x j) = x := Function.update_eq_self j x
    have hd := hasDerivAt_sturm_update j x l.2
    have hne : sturmScalarValue (Function.update x j (x j)) l.2 ≠ 0 := by rw [hx]; exact hl.ne'
    have hlog := (hd.log hne)
    rw [hx] at hlog
    exact (hlog.const_mul (l.1 : ℝ)).add (ih fun m hm => h m (List.mem_cons_of_mem _ hm))

end deriv


/-! ## The partial derivatives of a row without period terms -/

/-- The box is the product of its closed intervals. -/
theorem box_set_eq {n : ℕ} (b : CertifiedParameters n) :
    {y : Fin n → ℝ | b.Mem y} =
      Set.pi Set.univ (fun i => Set.Icc ((b.boxes i).lo : ℝ) ((b.boxes i).hi : ℝ)) := by
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
    CertifiedParameters.Mem, RatInterval.Contains]

/-- Computed: every box has positive width (the partial derivatives within the box are then derivatives). -/
def boxesNondegenerate {n : ℕ} (b : CertifiedParameters n) : Bool :=
  (List.finRange n).all fun i => decide ((b.boxes i).lo < (b.boxes i).hi)

theorem uniqueDiffOn_box {n : ℕ} (b : CertifiedParameters n) (hb : boxesNondegenerate b = true) :
    UniqueDiffOn ℝ {y : Fin n → ℝ | b.Mem y} := by
  rw [box_set_eq]
  have hlt : ∀ i, ((b.boxes i).lo : ℝ) < (b.boxes i).hi := by
    intro i
    have := List.all_eq_true.1 hb i (List.mem_finRange i)
    exact_mod_cast of_decide_eq_true this
  refine uniqueDiffOn_convex (convex_pi fun i _ => convex_Icc _ _) ?_
  rw [interior_pi_set Set.finite_univ]
  refine ⟨fun i => (((b.boxes i).lo : ℝ) + (b.boxes i).hi) / 2, ?_⟩
  intro i _
  dsimp only
  rw [interior_Icc]
  exact ⟨by linarith [hlt i], by linarith [hlt i]⟩

theorem partial_periodless {n : ℕ} (c : IntrinsicSolvedCurveData n) (ch : LegChoice)
    (b : CertifiedParameters n) (r : NormalizationRow n) (hr : r.periodTerms = [])
    (hb : boxesNondegenerate b = true) {x : Fin n → ℝ} (hx : b.Mem x)
    (hl : ∀ l ∈ r.logTerms, 0 < sturmScalarValue x l.2) (j : Fin n) :
    r.partial c ch b x j = sturmScalarValue x (ClosedFormComplexPolynomial.dPoly j r.algebraicTerm) +
      (r.logTerms.map fun l => (l.1 : ℝ) *
        (sturmScalarValue x (ClosedFormComplexPolynomial.dPoly j l.2) / sturmScalarValue x l.2)).sum := by
  have hdiff := r.differentiableAt_value_of_periodless c ch hr hl
  unfold NormalizationRow.partial
  rw [hdiff.fderivWithin ((uniqueDiffOn_box b hb) x hx)]
  have hL : HasDerivAt (fun t : ℝ => Function.update x j t) (Pi.single j (1 : ℝ)) (x j) := by
    rw [hasDerivAt_pi]
    intro i
    by_cases h : i = j
    · subst h; simpa using hasDerivAt_id' (x i)
    · simpa [Function.update_of_ne h, Pi.single_eq_of_ne h] using hasDerivAt_const (x j) (x i)
  have hF : HasFDerivAt (fun y => r.value c ch y) (fderiv ℝ (fun y => r.value c ch y) x)
      (Function.update x j (x j)) := by
    rw [Function.update_eq_self]; exact hdiff.hasFDerivAt
  have hcomp := hF.comp_hasDerivAt (x j) hL
  have hline : HasDerivAt (fun t : ℝ => r.value c ch (Function.update x j t))
      (sturmScalarValue x (ClosedFormComplexPolynomial.dPoly j r.algebraicTerm) +
        (r.logTerms.map fun l => (l.1 : ℝ) *
          (sturmScalarValue x (ClosedFormComplexPolynomial.dPoly j l.2) / sturmScalarValue x l.2)).sum)
      (x j) := by
    have h1 := hasDerivAt_sturm_update j x r.algebraicTerm
    have h2 := hasDerivAt_logSum_update j x r.logTerms hl
    have h3 := (h1.add h2).add_const ((r.piTerm : ℝ) * Real.pi)
    have e : (fun t : ℝ => r.value c ch (Function.update x j t)) = fun t =>
        sturmScalarValue (Function.update x j t) r.algebraicTerm +
          (r.logTerms.map fun l => (l.1 : ℝ) *
            Real.log (sturmScalarValue (Function.update x j t) l.2)).sum + (r.piTerm : ℝ) * Real.pi := by
      funext t; exact r.value_of_periodless c ch hr _
    rw [e]
    exact h3
  exact hcomp.unique hline

/-- The interval of the derived log terms `c · (∂e / e)` (reciprocal of the strictly positive `e`). -/
def logPartialInterval {n : ℕ} (b : CertifiedParameters n)
    (Ls : List (ℚ × ClosedFormScalarExpr n × ClosedFormScalarExpr n)) : RatInterval :=
  Ls.foldl (fun acc l => RatInterval.add acc (RatInterval.scale l.1
    ((scalarEnclosure b l.2.2).mul (ratInvPos (scalarEnclosure b l.2.1))))) ⟨0, 0⟩

theorem logPartialInterval_sound {n : ℕ} (b : CertifiedParameters n)
    (Ls : List (ℚ × ClosedFormScalarExpr n × ClosedFormScalarExpr n))
    (hpos : ∀ l ∈ Ls, (scalarEnclosure b l.2.1).strictPositive = true) {x : Fin n → ℝ} (hx : b.Mem x) :
    (logPartialInterval b Ls).Contains
      (Ls.map fun l => (l.1 : ℝ) * (sturmScalarValue x l.2.2 / sturmScalarValue x l.2.1)).sum := by
  unfold logPartialInterval
  have key : ∀ (Ls : List (ℚ × ClosedFormScalarExpr n × ClosedFormScalarExpr n)),
      (∀ l ∈ Ls, (scalarEnclosure b l.2.1).strictPositive = true) →
      ∀ {A : RatInterval} {v : ℝ}, A.Contains v →
        (Ls.foldl (fun acc l => RatInterval.add acc (RatInterval.scale l.1
          ((scalarEnclosure b l.2.2).mul (ratInvPos (scalarEnclosure b l.2.1))))) A).Contains
          (v + (Ls.map fun l => (l.1 : ℝ) * (sturmScalarValue x l.2.2 / sturmScalarValue x l.2.1)).sum) := by
    intro Ls
    induction Ls with
    | nil => intro _ A v hA; simpa using hA
    | cons l rest ih =>
      intro hp A v hA
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hl := hp l (List.mem_cons_self ..)
      have hterm : (RatInterval.scale l.1 ((scalarEnclosure b l.2.2).mul
          (ratInvPos (scalarEnclosure b l.2.1)))).Contains
          ((l.1 : ℝ) * (sturmScalarValue x l.2.2 / sturmScalarValue x l.2.1)) := by
        rw [div_eq_mul_inv]
        exact RatInterval.contains_scale (RatInterval.contains_mul (scalarEnclosure_sound b l.2.2 hx)
          (contains_ratInvPos hl (scalarEnclosure_sound b l.2.1 hx))) l.1
      have := ih (fun m hm => hp m (List.mem_cons_of_mem _ hm)) (RatInterval.contains_add hA hterm)
      rw [show v + ((l.1 : ℝ) * (sturmScalarValue x l.2.2 / sturmScalarValue x l.2.1) +
        (rest.map fun l => (l.1 : ℝ) * (sturmScalarValue x l.2.2 / sturmScalarValue x l.2.1)).sum) =
        (v + (l.1 : ℝ) * (sturmScalarValue x l.2.2 / sturmScalarValue x l.2.1)) +
        (rest.map fun l => (l.1 : ℝ) * (sturmScalarValue x l.2.2 / sturmScalarValue x l.2.1)).sum by ring]
      exact this
  have := key Ls hpos (A := ⟨0, 0⟩) (v := 0) ⟨by simp, by simp⟩
  simpa using this

end CatalanCore.Uniform.Decay.Machine
