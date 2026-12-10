module

public import CatalanCore.Uniform.Root.G239.Curve.Affine
public import CatalanCore.Uniform.Root.G239.Curve.PolynomialFamily

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.IntegerPolynomial

noncomputable def insertTail {n : ℕ} : (Fin n → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.cases 0 (fun j => ContinuousLinearMap.proj j))

noncomputable def sectionValue {n : ℕ} (p : Fin n → Poly (n+1)) (t : ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ := fun i => value (p i) (Fin.cons t x)

noncomputable def sectionDerivative {n : ℕ} (p : Fin n → Poly (n+1)) (t : ℝ)
    (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun i => (differential (p i) (Fin.cons t x)).comp insertTail)

theorem insertTail_single {n : ℕ} (j : Fin n) :
    insertTail (Pi.single j 1) = (Pi.single j.succ 1 : Fin (n+1) → ℝ) := by
  classical
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [insertTail,Pi.single_apply]
  · simp [insertTail,Pi.single_apply]

theorem insert_hasFDerivAt {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => Fin.cons t y) insertTail x := by
  apply hasFDerivAt_pi.mpr
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa [insertTail] using hasFDerivAt_const t x
  · change HasFDerivAt (fun y : Fin n → ℝ => y k) (ContinuousLinearMap.proj k) x
    exact hasFDerivAt_apply k x

theorem section_hasFDerivAt {n : ℕ} (p : Fin n → Poly (n+1)) (t : ℝ)
    (x : Fin n → ℝ) : HasFDerivAt (sectionValue p t) (sectionDerivative p t x) x := by
  apply hasFDerivAt_pi.mpr
  intro i
  change HasFDerivAt (fun y => value (p i) (Fin.cons t y))
    ((differential (p i) (Fin.cons t x)).comp insertTail) x
  exact (hasFDerivAt (p i) (Fin.cons t x)).comp x (insert_hasFDerivAt t x)

theorem sectionDerivative_column {n : ℕ} (p : Fin n → Poly (n+1))
    (t : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    sectionDerivative p t x (Pi.single j 1) i =
      value (derivative (p i) j.succ) (Fin.cons t x) := by
  change differential (p i) (Fin.cons t x) (insertTail (Pi.single j 1)) = _
  rw [insertTail_single,derivative_value]

theorem section_continuous {n : ℕ} (p : Fin n → Poly (n+1)) :
    Continuous (fun z : ℝ × (Fin n → ℝ) => sectionValue p z.1 z.2) := by
  have hp : Continuous (fun z : ℝ × (Fin n → ℝ) => (Fin.cons z.1 z.2 : Fin (n+1) → ℝ)) := by
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact continuous_fst
    · exact (continuous_apply k).comp continuous_snd
  apply continuous_pi
  intro i
  exact (continuous (p i)).comp hp

theorem section_parameter_affine {n : ℕ} (p : Fin n → Poly (n+1))
    (t c : ℝ) (x : Fin n → ℝ) (i : Fin n)
    (hdegree : ∀ u ∈ p i, u.powers 0≤1) :
    sectionValue p t x i = sectionValue p c x i +
      (t-c)*value (derivative (p i) 0) (Fin.cons c x) := by
  classical
  have he : Function.update (Fin.cons c x : Fin (n+1) → ℝ) 0 t =
      (Fin.cons t x : Fin (n+1) → ℝ) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simp
  have h := affine_coordinate (p i) (Fin.cons c x) 0 t hdegree
  rw [he] at h
  simpa only [sectionValue,Fin.cons_zero] using h

#print axioms section_hasFDerivAt
#print axioms sectionDerivative_column
#print axioms section_continuous
#print axioms section_parameter_affine

end CatalanCore.Uniform.Root.G239.Curve.IntegerPolynomial
