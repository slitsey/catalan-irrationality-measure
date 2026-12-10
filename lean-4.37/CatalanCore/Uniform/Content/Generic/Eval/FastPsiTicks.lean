module

public import CatalanCore.Uniform.Content.Generic.UR.JetFormulaPsiEnclosure

/-! # Fast psi lower bounds: a once-checked Taylor row, then lookup per atom

General for any `ClosedExpr` whose psi coefficients sum to `0` (so the centre `psiR (7/2)` never
appears) and whose psi arguments lie in `(0, 1]`.  Both conditions are checked Booleans on the
expression (`psiAtomsInUnit`, `psiWeightZero`), not assumptions.

Pattern (lean-efficient 3.4): the row `(jetPsiRows p d).psi` is kernel-checked ONCE against a
literal (`ivFlat … = flat`), and each chunk of atoms is then evaluated by `jetPsiTicks` on the
literal row.  Each chunk is one declaration `L ≤ (jetPsiTicks T p d (fastRows flat) chunk).lo`;
the soundness lemmas below turn these integers into a bound on `e.eval`.
The private `jetPsiTicks_sound` / `center_terms` of `JetFormulaPsiEnclosure` are copied out here.
-/

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.Eval
open CatalanCore.Uniform.Content.Generic.UR

/-- Flatten fixed-point intervals to `lo, hi, lo, hi, …` (structural). -/
def ivFlat : List Iv → List ℤ
  | [] => []
  | a :: as => a.lo :: a.hi :: ivFlat as

/-- Inverse of `ivFlat` (structural). -/
def ivOfFlat : List ℤ → List Iv
  | lo :: hi :: r => ⟨lo, hi⟩ :: ivOfFlat r
  | _ => []

theorem ivOfFlat_ivFlat (l : List Iv) : ivOfFlat (ivFlat l) = l := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [ivFlat, ivOfFlat, ih]

/-- The row structure built from a flat literal; only the digamma row is used. -/
def fastRows (flat : List ℤ) : ClosedTaylorRows := ⟨ivOfFlat flat, [], []⟩

theorem fastRows_eq (p d : ℕ) (flat : List ℤ) (h : ivFlat (jetPsiRows p d).psi = flat) :
    fastRows flat = jetPsiRows p d := by
  have h1 : ivOfFlat flat = (jetPsiRows p d).psi := by rw [← h, ivOfFlat_ivFlat]
  calc fastRows flat = ⟨(jetPsiRows p d).psi, [], []⟩ := by rw [fastRows, h1]
    _ = jetPsiRows p d := rfl

/-- Checked Boolean: every psi argument lies in `(0, 1]`. -/
def psiAtomsInUnit (xs : List (ℚ × ℚ)) : Bool :=
  xs.all fun a => decide (0 < a.1 ∧ a.1 ≤ 1)

/-- Checked Boolean: the psi coefficients sum to zero. -/
def psiWeightZero (xs : List (ℚ × ℚ)) : Bool :=
  decide ((xs.map Prod.snd).sum = 0)

theorem psiAtomsInUnit_pos {xs : List (ℚ × ℚ)} (h : psiAtomsInUnit xs = true) :
    ∀ a ∈ xs, 0 < a.1 := by
  intro a ha
  have := List.all_eq_true.mp h a ha
  simp only [decide_eq_true_eq] at this
  exact this.1

theorem psiWeightZero_sum {xs : List (ℚ × ℚ)} (h : psiWeightZero xs = true) :
    (xs.map Prod.snd).sum = 0 := by
  simpa [psiWeightZero] using h

/-- Soundness of the lookup on a literal row (copied out of the private jet lemma). -/
theorem fastPsiTicks_sound (T p d : ℕ) (flat : List ℤ)
    (hrow : ivFlat (jetPsiRows p d).psi = flat) (atoms : List (ℚ × ℚ))
    (hatoms : psiAtomsInUnit atoms = true) :
    EncT T (jetPsiTicks T p d (fastRows flat) atoms)
      (ClosedExpr.evalTerms (fun q : ℚ => psiR (q:ℝ) - psiR (7/2)) atoms) := by
  rw [fastRows_eq p d flat hrow]
  have h := psiAtomsInUnit_pos hatoms
  clear hatoms
  induction atoms with
  | nil => simp [jetPsiTicks, ClosedExpr.evalTerms, EncT]
  | cons a as ih =>
    exact enc_add (closedToFixed_sound (ClosedInterval.has_scale (jetPsiCentered_sound p d
      (h a (by simp))) a.2)) (ih (fun b hb => h b (by simp [hb])))

/-- One chunk: an integer `L ≤ lo` bounds the centred psi sum below by `L / T`. -/
theorem fastPsi_chunk_lower (T p d : ℕ) (hT : 0 < T) (flat : List ℤ)
    (hrow : ivFlat (jetPsiRows p d).psi = flat) (atoms : List (ℚ × ℚ))
    (hatoms : psiAtomsInUnit atoms = true) (L : ℤ)
    (h : decide (L ≤ (jetPsiTicks T p d (fastRows flat) atoms).lo) = true) :
    (L : ℝ) / T ≤ ClosedExpr.evalTerms (fun q : ℚ => psiR (q:ℝ) - psiR (7/2)) atoms := by
  have hL : L ≤ (jetPsiTicks T p d (fastRows flat) atoms).lo := of_decide_eq_true h
  have hs := (fastPsiTicks_sound T p d flat hrow atoms hatoms).1
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [div_le_iff₀ hT']
  exact (Int.cast_le.mpr hL).trans hs

theorem evalTerms_append' {α : Type} (f : α → ℝ) (xs ys : List (α × ℚ)) :
    ClosedExpr.evalTerms f (xs ++ ys) = ClosedExpr.evalTerms f xs + ClosedExpr.evalTerms f ys := by
  simp only [ClosedExpr.evalTerms, List.map_append, List.sum_append]

/-- Chunks add: `(L₁ + L₂) / T ≤` the sum over the concatenation. -/
theorem fastPsi_lower_append (T : ℕ) (f : ℚ → ℝ) (xs ys : List (ℚ × ℚ)) (L₁ L₂ : ℤ)
    (h₁ : (L₁ : ℝ) / T ≤ ClosedExpr.evalTerms f xs)
    (h₂ : (L₂ : ℝ) / T ≤ ClosedExpr.evalTerms f ys) :
    ((L₁ + L₂ : ℤ) : ℝ) / T ≤ ClosedExpr.evalTerms f (xs ++ ys) := by
  rw [evalTerms_append', Int.cast_add, add_div]
  exact add_le_add h₁ h₂

private theorem center_terms' (atoms : List (ℚ × ℚ)) :
    ClosedExpr.evalTerms (fun q : ℚ => psiR (q:ℝ) - psiR (7/2)) atoms =
      ClosedExpr.evalTerms (fun q : ℚ => psiR (q:ℝ)) atoms -
        ((atoms.map Prod.snd).sum : ℝ) * psiR (7/2) := by
  induction atoms with
  | nil => simp [ClosedExpr.evalTerms]
  | cons a as ih =>
    change (a.2:ℝ) * (psiR (a.1:ℝ) - psiR (7/2)) +
      ClosedExpr.evalTerms (fun q : ℚ => psiR (q:ℝ) - psiR (7/2)) as =
      (a.2:ℝ) * psiR (a.1:ℝ) + ClosedExpr.evalTerms (fun q : ℚ => psiR (q:ℝ)) as -
        (((a.2 + (as.map Prod.snd).sum : ℚ) : ℝ) * psiR (7/2))
    rw [ih, Rat.cast_add]
    ring

/-- With zero total weight the centred sum is the plain psi sum. -/
theorem fastPsi_centred_eq (atoms : List (ℚ × ℚ)) (hz : psiWeightZero atoms = true) :
    ClosedExpr.evalTerms (fun q : ℚ => psiR (q:ℝ) - psiR (7/2)) atoms =
      ClosedExpr.evalTerms (fun q : ℚ => psiR (q:ℝ)) atoms := by
  rw [center_terms', psiWeightZero_sum hz, Rat.cast_zero, zero_mul, sub_zero]

/-- The part of `e` handled by the built evaluator: rational and log terms only. -/
def fastPsiRest (e : ClosedExpr) : ClosedExpr := ⟨e.rat, e.logs, [], [], []⟩

/-- Final assembly: a bound `B ≤` (rat + logs) and `L / T ≤` the centred psi sum give a bound
on `e.eval`, for any `e` with no psi1 / logGamma atoms and zero psi weight. -/
theorem fastPsi_eval_lower (e : ClosedExpr) (hp1 : e.psi1 = []) (hg : e.logGamma = [])
    (hz : psiWeightZero e.psi = true) (T : ℕ) (L : ℤ) (B : ℝ)
    (hB : B ≤ (fastPsiRest e).eval)
    (hL : (L : ℝ) / T ≤ ClosedExpr.evalTerms (fun q : ℚ => psiR (q:ℝ) - psiR (7/2)) e.psi) :
    B + (L : ℝ) / T ≤ e.eval := by
  rw [fastPsi_centred_eq e.psi hz] at hL
  have he : e.eval = (fastPsiRest e).eval +
      ClosedExpr.evalTerms (fun q : ℚ => psiR (q:ℝ)) e.psi := by
    simp only [fastPsiRest, ClosedExpr.eval, hp1, hg, ClosedExpr.evalTerms, List.map_nil,
      List.sum_nil, add_zero]
  rw [he]
  exact add_le_add hB hL

#print axioms fastPsi_eval_lower
end CatalanCore.Uniform.Content.Generic.Eval
