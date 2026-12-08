module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Box
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.MeanValue
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Preconditioned

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period
open CatalanCore.Uniform.Decay.CurveSign

structure Box (n : ℕ) where
  lo : Fin n → ℚ
  hi : Fin n → ℚ
  A : Matrix (Fin n) (Fin n) ℚ
  B : Matrix (Fin n) (Fin n) ℚ
  q : ℚ

def Box.midpoint {n : ℕ} (b : Box n) (j : Fin n) : ℚ := (b.lo j+b.hi j)/2

noncomputable def tailEmbed (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.cases 0 (fun j => ContinuousLinearMap.proj j))

theorem tailEmbed_apply (n : ℕ) (y : Fin n → ℝ) : tailEmbed n y=Fin.cons 0 y := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j <;> rfl

theorem tailEmbed_single {n : ℕ} (j : Fin n) : tailEmbed n (Pi.single j 1)=Pi.single j.succ 1 := by
  rw [tailEmbed_apply]
  ext k
  refine Fin.cases ?_ (fun l => ?_) k <;> simp [Pi.single_apply]

theorem pack_hasFDerivAt {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    HasFDerivAt (fun z : Fin n → ℝ => Fin.cons t z) (tailEmbed n) y := by
  have h := (tailEmbed n).hasFDerivAt.add_const (Fin.cons t (0 : Fin n → ℝ)) (x := y)
  have he : (fun z : Fin n → ℝ => tailEmbed n z+Fin.cons t (0 : Fin n → ℝ))=(fun z : Fin n → ℝ => (Fin.cons t z : Fin (n+1) → ℝ)) := by
    ext z j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [tailEmbed_apply]
  simpa only [he] using h

noncomputable def algebraicValue {n : ℕ} (e : Fin n → Scalar (n+1)) (t : ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (e i).eval (Fin.cons t y)

noncomputable def algebraicDerivative {n : ℕ} (e : Fin n → Scalar (n+1)) (t : ℝ) (y : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun i => ((e i).differential (Fin.cons t y)).comp (tailEmbed n))

theorem algebraic_hasFDerivAt {n : ℕ} (e : Fin n → Scalar (n+1)) (t : ℝ) (y : Fin n → ℝ) :
    HasFDerivAt (algebraicValue e t) (algebraicDerivative e t y) y := by
  apply hasFDerivAt_pi.mpr
  intro i
  exact ((e i).hasFDerivAt (Fin.cons t y)).comp y (pack_hasFDerivAt t y)

theorem algebraicDerivative_single {n : ℕ} (e : Fin n → Scalar (n+1)) (t : ℝ) (y : Fin n → ℝ) (i j : Fin n) :
    algebraicDerivative e t y (Pi.single j 1) i=((e i).derivative j.succ).eval (Fin.cons t y) := by
  simp only [algebraicDerivative,ContinuousLinearMap.pi_apply,ContinuousLinearMap.comp_apply,
    tailEmbed_single,Scalar.differential_column]

theorem pack_inBox {n : ℕ} (tlo thi : ℚ) (lo hi : Fin n → ℚ) {t : ℝ} {y : Fin n → ℝ}
    (ht : (tlo : ℝ)≤t ∧ t≤(thi : ℝ)) (hy : InBox lo hi y) :
    InBox (Fin.cons tlo lo) (Fin.cons thi hi) (Fin.cons t y) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ht
  · exact hy j

def Box.residual {n : ℕ} (b : Box n) (e : Fin n → Scalar (n+1)) (tlo thi : ℚ) (i : Fin n) : RatInterval :=
  ((e i).enclosure (Fin.cons tlo (b.midpoint)) (Fin.cons thi (b.midpoint))).value

def Box.jacobian {n : ℕ} (b : Box n) (e : Fin n → Scalar (n+1)) (tlo thi : ℚ) (i j : Fin n) : RatInterval :=
  ((e i).enclosure (Fin.cons tlo b.lo) (Fin.cons thi b.hi)).column j.succ

def Box.parameterSlope {n : ℕ} (b : Box n) (e : Fin n → Scalar (n+1)) (tlo thi : ℚ) (i : Fin n) : RatInterval :=
  RatInterval.sum fun k =>
    (((e k).enclosure (Fin.cons tlo b.midpoint) (Fin.cons thi b.midpoint)).column 0).scale (b.A i k)

def Box.centreValue {n : ℕ} (b : Box n) (e : Fin n → Scalar (n+1)) (tlo thi : ℚ) (i : Fin n) : ℚ :=
  ∑ k, b.A i k * (e k).rationalValue (Fin.cons ((tlo+thi)/2) b.midpoint)

def Box.parameterDefect {n : ℕ} (b : Box n) (e : Fin n → Scalar (n+1)) (tlo thi : ℚ) (i : Fin n) : RatInterval :=
  meanValueInterval (RatInterval.point (b.centreValue e tlo thi i)) (b.parameterSlope e tlo thi i) tlo thi

def Box.check {n : ℕ} (b : Box n) (e : Fin n → Scalar (n+1)) (tlo thi : ℚ) : Bool :=
  decide (tlo≤thi) && defectCheck
    (boxCertificate b.lo b.hi b.A b.B (b.residual e tlo thi) (b.jacobian e tlo thi) b.q)
    (b.parameterDefect e tlo thi)

theorem Box.parameterDefect_contains {n : ℕ} (b : Box n) (e : Fin n → Scalar (n+1))
    (tlo thi : ℚ) (ho : tlo≤thi) (t : ℝ) (ht : (tlo : ℝ)≤t ∧ t≤(thi : ℝ)) (i : Fin n) :
    (b.parameterDefect e tlo thi i).Contains
      (∑ k, (b.A i k : ℝ) * (e k).eval (Fin.cons t (fun j => (b.midpoint j : ℝ)))) := by
  unfold Box.parameterDefect
  apply meanValueInterval_contains (f := fun s => ∑ k, (b.A i k : ℝ) * (e k).eval (Fin.cons s (fun j => (b.midpoint j : ℝ)))) (t := t) ho
    (RatInterval.point (b.centreValue e tlo thi i)) (b.parameterSlope e tlo thi i)
    (f' := fun s => ∑ k, (b.A i k : ℝ) * ((e k).derivative 0).eval (Fin.cons s (fun j => (b.midpoint j : ℝ))))
  · intro s hs
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
      (scalar_parameter_deriv (e k) (fun j => (b.midpoint j : ℝ)) s).const_mul (b.A i k : ℝ))
  · have h := RatInterval.contains_point (b.centreValue e tlo thi i)
    have hp : (fun k : Fin (n+1) => (((Fin.cons ((tlo+thi)/2) b.midpoint : Fin (n+1) → ℚ) k) : ℝ)) =
        Fin.cons (((tlo+thi)/2 : ℚ) : ℝ) (fun j => (b.midpoint j : ℝ)) := by
      ext k
      exact Fin.cases rfl (fun _ => rfl) k
    simpa only [Box.centreValue,Rat.cast_sum,Rat.cast_mul,Scalar.rationalValue_cast,hp] using h
  · intro s hs
    exact RatInterval.contains_sum fun k => RatInterval.contains_scale
      (((e k).enclosure_contains _ _ (pack_inBox tlo thi b.midpoint b.midpoint hs
        (fun j => ⟨le_rfl,le_rfl⟩))).2 0) (b.A i k)
  · exact ht

/-- One cancellation-preserving rational check works uniformly for every parameter. -/
theorem Box.check_sound {n : ℕ} (b : Box n) (e : Fin n → Scalar (n+1)) (tlo thi : ℚ)
    (h : b.check e tlo thi=true) (t : ℝ) (ht : (tlo : ℝ)≤t ∧ t≤(thi : ℝ)) :
    ∃!y : Fin n → ℝ,InBox b.lo b.hi y ∧ algebraicValue e t y=0 := by
  have hc : tlo≤thi ∧ defectCheck
      (boxCertificate b.lo b.hi b.A b.B (b.residual e tlo thi) (b.jacobian e tlo thi) b.q)
      (b.parameterDefect e tlo thi)=true := by
    simpa only [Box.check,Bool.and_eq_true,decide_eq_true_eq] using h
  have hh := defectCheck_sound (b.parameterDefect e tlo thi) hc.2
    (algebraicValue e t) (algebraicDerivative e t)
    (by
      intro y hy
      rw [boxCertificate_carrier] at hy ⊢
      exact (algebraic_hasFDerivAt e t y).hasFDerivWithinAt)
    (fun i => b.parameterDefect_contains e tlo thi hc.1 t ht i)
    (by
      intro y hy i j
      rw [boxCertificate_carrier] at hy
      change (b.jacobian e tlo thi i j).Contains (algebraicDerivative e t y (Pi.single j 1) i)
      rw [algebraicDerivative_single]
      exact ((e i).enclosure_contains _ _ (pack_inBox tlo thi b.lo b.hi ht hy)).2 j.succ)
  simpa only [boxCertificate_carrier,Set.mem_setOf_eq] using hh

#print axioms Box.check_sound
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period



