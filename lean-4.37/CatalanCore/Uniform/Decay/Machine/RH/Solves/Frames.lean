module

public import CatalanCore.Uniform.Decay.Machine.RH.Curve
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Model

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

namespace Solves
attribute [local instance] Classical.propDecidable

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ
abbrev Offset (P : Parameters) := Fin ((Beta.word P).length + 1)

/-- Bounded displacement from the nominal tuple. -/
def offset (P : Parameters) (o : Offset P) : Beta.Tuple := Beta.tuple P 0 o

noncomputable def offsetRow (P : Parameters) (o : Offset P) (a : Fin 2) (z : ℂ) : ℂ :=
  (if a = 0 then Beta.z₂ z else Beta.z₁ z) ^ (-(offset P o).g) *
    (1 - 1 / z) ^ (offset P o).h * z ^ (-(offset P o).C)

noncomputable def offsetColumn (P : Parameters) (o : Offset P) (z : ℂ) : ℂ :=
  z ^ (offset P o).b * (1 - z) ^ (offset P o).q

/-- The physical offset gauge; it is kept separate from the exponential diagonal. -/
noncomputable def offsetGauge (P : Parameters) (o : Offset P) (z : ℂ) : Fin 4 → ℂ :=
  ![offsetRow P o 0 z, offsetRow P o 1 z, 1, (offsetColumn P o z)⁻¹]

noncomputable def lowerOffsetGauge (P : Parameters) (o : Offset P) (I : Fin 9) (z : ℂ) : Fin 4 → ℂ :=
  if I = 2 ∨ I = 3 ∨ I = 4 ∨ I = 5 then
    ![offsetRow P o 1 z, offsetRow P o 0 z, 1, (offsetColumn P o z)⁻¹]
  else offsetGauge P o z

/-- The nominal sign class; physical offset signs are already present in offsetRow. -/
noncomputable def sign (P : Parameters) (_o : Offset P) (parity : Fin 2) : ℂ :=
  let p := Beta.nominal P parity
  (-1 : ℂ) ^ ((p.n : ℤ) + p.g + p.C)

noncomputable def leftWeight (P : Parameters) (o : Offset P) (parity : Fin 2) (z : ℂ) : ℂ :=
  -(Real.pi * Complex.I) * sign P o parity / Beta.sq z

noncomputable def rightWeight (t z : ℂ) : ℂ := -(Real.pi * Complex.I) * t / (2 * Beta.sq z)

/-- G10/G12 in the constant diagonal gauge where the first free-swap entry is 1.
The gap character is kappa squared; taking kappa on the circle also records its square root. -/
noncomputable def baseWeights (P : Parameters) (o : Offset P) (parity : Fin 2)
    (κ t : ℂ) (I : Fin 9) (z : ℂ) : Fin 4 → ℂ :=
  ![ (![1, 1, 1, 1] : Fin 4 → ℂ),
     ![-(leftWeight P o parity z)⁻¹, 1, leftWeight P o parity z, 1],
     ![κ⁻¹ ^ 2, -1, κ ^ 2, 1],
     ![κ⁻¹ ^ 2, 1, κ ^ 2, 1],
     ![κ⁻¹ ^ 2, 1, -κ, κ],
     ![κ⁻¹ ^ 2, 1, κ ^ 2, 1],
     ![κ⁻¹ ^ 2, 1, κ ^ 2, 1],
     ![-(rightWeight t z)⁻¹, 1, rightWeight t z, 1],
     ![1, 1, 1, 1] ] I

/-- An analytic continuation of the upper square root through the interior slit intervals. -/
noncomputable def intervalSq (I : Fin 9) (z : ℂ) : ℂ :=
  if I = 2 ∨ I = 3 ∨ I = 4 ∨ I = 5 then
    Complex.I * (1 - z) ^ (1 / 2 : ℂ) * (1 + z) ^ (1 / 2 : ℂ)
  else Beta.sq z

noncomputable def intervalOffsetRow (P : Parameters) (o : Offset P) (I : Fin 9)
    (a : Fin 2) (z : ℂ) : ℂ :=
  (if a = 0 then z + intervalSq I z else z - intervalSq I z) ^ (-(offset P o).g) *
    (1 - 1 / z) ^ (offset P o).h * z ^ (-(offset P o).C)

/-- The physical G10/G12 weights, with the offset gauge undone. The free-swap entries are
written after cancellation, so their values at 0 are analytic and nonzero as required. -/
noncomputable def weights (P : Parameters) (o : Offset P) (parity : Fin 2)
    (κ t : ℂ) (I : Fin 9) (a : Fin 4) (z : ℂ) : ℂ :=
  let l := offsetRow P o 0 z * leftWeight P o parity z
  let r := offsetRow P o 0 z * rightWeight t z
  let d₀ := intervalOffsetRow P o 2 0 z
  let d₁ := intervalOffsetRow P o 2 1 z
  let b := offsetColumn P o z
  (![ (![1, 1, 1, 1] : Fin 4 → ℂ),
      ![-l⁻¹, 1, l, 1],
      ![κ⁻¹ ^ 2 * d₁ / d₀, -d₀ / d₁, κ ^ 2, 1],
      ![κ⁻¹ ^ 2, 1, κ ^ 2, 1],
      ![κ⁻¹ ^ 2, 1, -κ / b, κ * b],
      ![κ⁻¹ ^ 2, 1, κ ^ 2, 1],
      ![κ⁻¹ ^ 2, 1, κ ^ 2, 1],
      ![-r⁻¹, 1, r, 1],
      ![1, 1, 1, 1] ] I) a
/-- The normalized gap parameter at size j; the midpoint lies strictly in (1,m1). -/
noncomputable def gapPhase {P : Parameters} (C : Curve P) (j : ℕ) : ℂ :=
  Complex.exp (-(P.n0 * j : ℝ) * (C.g 2 ((1 + C.m₁) / 2)).im * Complex.I)

noncomputable def phase {P : Parameters} (C : Curve P) (a : Fin 4) (z : ℂ) : ℂ :=
  if 0 ≤ z.im then C.g a z else star (C.g a (star z))

/-- The free-swap phase removed by the constant diagonal gauge of G12. -/
noncomputable def freePhase {P : Parameters} (C : Curve P) (j : ℕ) : ℂ :=
  Complex.exp ((P.n0 * j : ℝ) * (star (C.g 0 C.cb) - C.g 1 C.cb))

/-- The common diagonal exponential in the fixed free-swap gauge. Offset powers and the gap
and positive-ray characters occur explicitly in the physical limiting weights above. -/
noncomputable def outer {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ) : Mat :=
  Matrix.diagonal fun a => Complex.exp ((P.n0 * j : ℝ) * phase C a z) *
    (![1, freePhase C j, 1, 1] : Fin 4 → ℂ) a

noncomputable def outerConstant {P : Parameters} (C : Curve P) (j : ℕ) : Mat :=
  Matrix.diagonal fun a => Complex.exp ((P.n0 * j : ℝ) * C.l a) *
    (![1, freePhase C j, 1, 1] : Fin 4 → ℂ) a
/-- Upper band openings; lower openings are their reflected sets. The first two regions are
symmetric first-lens regions. Their geometric/sign properties belong to the contour theorem. -/
structure Lenses where
  left : Set ℂ
  right : Set ℂ
  rowLeft : Set ℂ
  rowRight : Set ℂ
  column : Set ℂ

noncomputable def signedOpening (U : Set ℂ) (v : ℂ) (z : ℂ) : ℂ :=
  if z ∈ U then -v⁻¹ else if star z ∈ U then v⁻¹ else 0

noncomputable def rawRowWeight (p : Beta.Tuple) (t : ℂ) (right : Bool) (z : ℂ) : ℂ :=
  -(Real.pi * Complex.I) * (if right then t / 2 else 1) *
    ((1 - 1 / z) ^ p.h * z ^ (-p.C) * Beta.z₂ z ^ (-p.g)) / Beta.sq z

/-- The ordered raw right factors: first lens, row opening, column opening.
Keeping this common right factor is necessary before comparing with the diagonal outer. -/
noncomputable def lensMatrix (P : Parameters) (D : Lenses) (j : ℕ) (t k : ℂ)
    (o : Offset P) (z : ℂ) : Mat :=
  let p := Beta.tuple P j o
  let c := Beta.z₂ z ^ (2 * p.g) * (if z ∈ D.left then 1 else if z ∈ D.right then k else 0)
  let r := signedOpening D.rowLeft (rawRowWeight p t false z) z +
    signedOpening D.rowRight (rawRowWeight p t true z) z
  let b := signedOpening D.column (z ^ p.b * (1 - z) ^ p.q) z
  (1 + Matrix.single 1 0 c) * (1 + Matrix.single 2 0 r) * (1 + Matrix.single 3 2 b)

/-- The real part of the band primitive, normalized at its left endpoint. -/
noncomputable def bandPhase {P : Parameters} (C : Curve P) (a b : Fin 4) (e : ℝ) (z : ℂ) : ℝ :=
  (∫ s : ℝ in (0 : ℝ)..1,
    (z - e) * (C.y a ((e : ℂ) + s * (z - e)) - C.y b ((e : ℂ) + s * (z - e)))).re

/-- Geometric and sign conditions on the common openings. No chart proof is included. -/
structure Lenses.Adapted {P : Parameters} (D : Lenses) (C : Curve P) (δ : ℝ) : Prop where
  open_left : IsOpen D.left
  open_right : IsOpen D.right
  open_rowLeft : IsOpen D.rowLeft
  open_rowRight : IsOpen D.rowRight
  open_column : IsOpen D.column
  bounded_left : IsBounded D.left
  bounded_right : IsBounded D.right
  bounded_rowLeft : IsBounded D.rowLeft
  bounded_rowRight : IsBounded D.rowRight
  bounded_column : IsBounded D.column
  symmetric_left : ∀ z, z ∈ D.left ↔ star z ∈ D.left
  symmetric_right : ∀ z, z ∈ D.right ↔ star z ∈ D.right
  rowLeft_upper : D.rowLeft ⊆ {z : ℂ | 0 < z.im}
  rowRight_upper : D.rowRight ⊆ {z : ℂ | 0 < z.im}
  column_upper : D.column ⊆ {z : ℂ | 0 < z.im}
  first_disjoint : Disjoint (closure D.left) (closure D.right)
  left_free : Disjoint (closure D.left) ((fun x : ℝ => (x : ℂ)) '' Ioo C.cb 1)
  right_free : Disjoint (closure D.right) ((fun x : ℝ => (x : ℂ)) '' Icc C.cb 1)
  left_trace : ∃ xL : ℝ, xL < C.uL ∧
    (∀ x : ℝ, (x : ℂ) ∈ D.left ↔ xL < x ∧ x < C.cb) ∧
    (∀ x ≤ xL, C.lensPhase x < -1) ∧
    (∀ x : ℝ, (x : ℂ) ∈ closure D.left ↔ xL ≤ x ∧ x ≤ C.cb)
  left_sign : ∀ z ∈ frontier D.left, 0 < z.im → C.lensPhase z < 0
  right_sign : ∀ z ∈ frontier D.right, 0 ≤ z.im → C.lensPhase z < δ / (2 * P.n0)
  positive_exterior : ∀ x : ℝ, 1 < x → (x : ℂ) ∉ D.right → C.lensPhase x < δ / (2 * P.n0)
  rowLeft_in_first : closure D.rowLeft ⊆ D.left
  rowRight_in_first : closure D.rowRight ⊆ D.right
  column_outside_first : Disjoint (closure D.column) (closure D.left ∪ closure D.right)
  rowLeft_trace : ∀ x : ℝ, (x : ℂ) ∈ closure D.rowLeft ↔ x ∈ Icc C.uL (-1)
  rowRight_trace : ∀ x : ℝ, (x : ℂ) ∈ closure D.rowRight ↔ x ∈ Icc C.m₁ C.m₂
  column_trace : ∀ x : ℝ, (x : ℂ) ∈ closure D.column ↔ x ∈ Icc C.s₁ C.s₂
  rowLeft_collar : ∀ x ∈ Ioo C.uL (-1), ∃ r > (0 : ℝ),
    Metric.ball (x : ℂ) r ∩ {z : ℂ | 0 < z.im} ⊆ D.rowLeft
  rowRight_collar : ∀ x ∈ Ioo C.m₁ C.m₂, ∃ r > (0 : ℝ),
    Metric.ball (x : ℂ) r ∩ {z : ℂ | 0 < z.im} ⊆ D.rowRight
  column_collar : ∀ x ∈ Ioo C.s₁ C.s₂, ∃ r > (0 : ℝ),
    Metric.ball (x : ℂ) r ∩ {z : ℂ | 0 < z.im} ⊆ D.column
  rowLeft_positive : ∀ z ∈ closure D.rowLeft, 0 < z.im → 0 < bandPhase C 0 2 C.uL z
  rowRight_positive : ∀ z ∈ closure D.rowRight, 0 < z.im → 0 < bandPhase C 0 2 C.m₁ z
  column_positive : ∀ z ∈ closure D.column, 0 < z.im → 0 < bandPhase C 2 3 C.s₁ z
  bands_disjoint : Pairwise (fun a b : Fin 3 => Disjoint
    ((![closure D.rowLeft, closure D.rowRight, closure D.column] : Fin 3 → Set ℂ) a)
    ((![closure D.rowLeft, closure D.rowRight, closure D.column] : Fin 3 → Set ℂ) b))
/-- The finite marked points. Infinity is handled by the normalization chart. -/
def marked {P : Parameters} (C : Curve P) : Set ℂ :=
  {(C.uL : ℂ), -1, (C.cb : ℂ), 0, (C.s₁ : ℂ), (C.s₂ : ℂ), 1, (C.m₁ : ℂ), (C.m₂ : ℂ)}

/-- The local jump and endpoint conditions of Beta.IsRow; no condition at infinity. -/
structure RowOn (U : Set ℂ) (p : Beta.Tuple) (t k : ℂ) (v : ℂ → Fin 4 → ℂ) : Prop where
  holo : DifferentiableOn ℂ v {z | z ∈ U ∧ z.im ≠ 0}
  jump : ∀ x : ℝ, (x : ℂ) ∈ U → x ≠ -1 → x ≠ 0 → x ≠ 1 →
    ∃ F : ℂ → Fin 4 → ℂ, AnalyticAt ℂ F x ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → v z = F z) ∧ (z.im < 0 → v z ᵥ* Beta.jump p t k x z = F z)
  zero : (0 : ℂ) ∈ U → ∃ A : ℝ, ∀ᶠ z in 𝓝 (0 : ℂ), z.im ≠ 0 → ‖v z‖ ≤ A
  one : (1 : ℂ) ∈ U → ∃ A : ℝ, ∀ᶠ z in 𝓝 (1 : ℂ), z.im ≠ 0 → ‖v z‖ ≤ A
  neg_one : (-1 : ℂ) ∈ U → ∃ A : ℝ, ∀ᶠ z in 𝓝 (-1 : ℂ), z.im ≠ 0 →
    ‖v z 0‖ ≤ A ∧ ‖v z 1‖ ≤ A ∧ ‖v z 2‖ ≤ A * ‖z + 1‖ ^ (-1 / 2 : ℝ) ∧ ‖v z 3‖ ≤ A

/-- A row of the physical limiting frame on one chart, before imposing a zero at infinity. -/
structure ModelRowOn (e : Ends) (v : ℤ) (U : Set ℂ)
    (w : Fin 9 → Fin 4 → ℂ → ℂ) (f : Fin 4 → ℂ → ℂ) : Prop where
  holo : ∀ a, DifferentiableOn ℂ (f a) {z | z ∈ U ∧ z.im ≠ 0}
  jump : ∀ I, ∀ x ∈ e.interval I, (x : ℂ) ∈ U → ∀ a,
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F x ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → f a z = F z) ∧
      (z.im < 0 → f (Ends.sheet I a) z * w I a z = F z)
  ends : ∀ p ∈ e.endOrder, (p.1 : ℂ) ∈ U → ∀ a,
    ∃ A : ℝ, ∀ᶠ z in 𝓝 (p.1 : ℂ), z.im ≠ 0 → ‖f a z‖ ≤ A * ‖z - p.1‖ ^ p.2 a
  zero : (0 : ℂ) ∈ U → ∀ a, ∃ A : ℝ, ∀ᶠ z in 𝓝 (0 : ℂ), z.im ≠ 0 → ‖f a z‖ ≤ A
  infty : U ∈ cobounded ℂ → ∀ a, ∃ A : ℝ, ∀ᶠ z in cobounded ℂ, z.im ≠ 0 →
    ‖f a z‖ ≤ A * ‖z‖ ^ ((![v, 1, 0, -v] : Fin 4 → ℤ) a)
noncomputable def normalizedFrame (P : Parameters) (C : Curve P) (D : Lenses)
    (F : ℕ → ℂ → ℂ → Offset P → ℂ → Mat)
    (j : ℕ) (t k : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  F j t k o z * lensMatrix P D j t k o z * (outer C j z)⁻¹

noncomputable def inftyPowers (P : Parameters) (o : Offset P) (z : ℂ) : Mat :=
  Matrix.diagonal (![z ^ (-((offset P o).n : ℤ)), z⁻¹, 1, z ^ (offset P o).n] : Fin 4 → ℂ)
/-- One exact local chart. Left constants have already been absorbed into F.
The chart limit M is allowed to be non-diagonal and is compared using the common outer.
The common raw lens factor cancels when taking ratios of two chart frames. -/
structure Local (P : Parameters) (C : Curve P) (δ : ℝ) (D : Lenses) (U : Set ℂ) where
  open_set : IsOpen U
  F : ℕ → ℂ → ℂ → Offset P → ℂ → Mat
  M : ℂ → ℂ → Offset P → Fin 2 → ℂ → Mat
  start : ℕ
  unit : ∀ j ≥ start, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
    ∀ o z, z ∈ U → z.im ≠ 0 → IsUnit (F j t k o z)
  holomorphic : ∀ j ≥ start, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
    ∀ o, DifferentiableOn ℂ (F j t k o) {z | z ∈ U ∧ z.im ≠ 0}
  exact : ∀ j ≥ start, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
    ∀ V : Set ℂ, IsOpen V → V ⊆ U → ∀ (o : Offset P) v, RowOn V (Beta.tuple P j o) t k v →
      ∃ h : ℂ → Fin 4 → ℂ, DifferentiableOn ℂ h V ∧
        ∀ z ∈ V, z.im ≠ 0 → h z = v z ᵥ* (F j t k o z)⁻¹
  converse : ∀ j ≥ start, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
    ∀ V : Set ℂ, IsOpen V → V ⊆ U → ∀ (o : Offset P) h, DifferentiableOn ℂ h V →
      RowOn V (Beta.tuple P j o) t k (fun z => h z ᵥ* F j t k o z)
  marked_bound :
    (∀ p : Fin 2, (p.val : ℂ) ∈ U → ∃ r > (0 : ℝ), Metric.ball (p.val : ℂ) r ⊆ U ∧
      ∃ A > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
      ∀ o z, 0 < ‖z - (p.val : ℂ)‖ → ‖z - (p.val : ℂ)‖ < r → z.im ≠ 0 →
        let N := normalizedFrame P C D F j t k o z
        ‖N‖ ≤ A ∧ (if p = 0 then ‖N⁻¹‖ ≤ A else ‖N⁻¹ 2‖ ≤ A ∧ ‖N⁻¹ 3‖ ≤ A)) ∧
    (U ∈ cobounded ℂ → ∃ r > (0 : ℝ), (∀ z : ℂ, r⁻¹ < ‖z‖ → z ∈ U) ∧
      ∃ A > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
      ∀ o z, r⁻¹ < ‖z‖ → z.im ≠ 0 →
        let N := normalizedFrame P C D F j t k o z * inftyPowers P o z
        ‖N‖ ≤ A ∧ ‖N⁻¹‖ ≤ A)
  model_unit : ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 → ∀ o parity z,
    z ∈ U → z.im ≠ 0 → IsUnit (M κ t o parity z)
  model_holo : ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 → ∀ o parity,
    DifferentiableOn ℂ (M κ t o parity) {z | z ∈ U ∧ z.im ≠ 0}
  model_type : ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 → ∀ o parity r,
    ModelRowOn C.toEnds ((offset P o).n : ℤ) U (weights P o parity κ t)
      (fun a z => M κ t o parity z r a)
  model_bounded : ∀ K : Set ℂ, IsCompact K → K ⊆ U \ marked C →
    ∃ B > (0 : ℝ), ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 → ∀ o parity z, z ∈ K → z.im ≠ 0 →
      ‖M κ t o parity z‖ ≤ B ∧ ‖(M κ t o parity z)⁻¹‖ ≤ B
  model_continuous : ∀ K : Set ℂ, IsCompact K → K ⊆ U \ marked C →
    ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 → ∀ ε > 0,
      ∀ᶠ p : ℂ × ℂ in 𝓝[{p : ℂ × ℂ | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1}] (κ, t),
      ∀ o parity z, z ∈ K → z.im ≠ 0 →
        ‖M p.1 p.2 o parity z - M κ t o parity z‖ ≤ ε ∧
        ‖(M p.1 p.2 o parity z)⁻¹ - (M κ t o parity z)⁻¹‖ ≤ ε
  normalization : U ∈ cobounded ℂ → ∀ j ≥ start, ∀ t : ℂ, ‖t‖ = 1 →
    ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) → ∀ o,
      Tendsto (fun z : ℂ => F j t k o z * Matrix.diagonal
        (![z ^ (-((Beta.tuple P j o).n : ℤ)), z⁻¹, 1, z ^ (Beta.tuple P j o).n] : Fin 4 → ℂ))
        (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0})
        (𝓝 (outerConstant C j))
  model_normalization : U ∈ cobounded ℂ → ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 → ∀ o parity,
    Tendsto (fun z : ℂ => M κ t o parity z * Matrix.diagonal
      (![z ^ (-((offset P o).n : ℤ)), z⁻¹, 1, z ^ (offset P o).n] : Fin 4 → ℂ))
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 1)
  limit : ∀ K : Set ℂ, IsCompact K → K ⊆ U \ marked C →
    ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
    ∀ o z, z ∈ K → z.im ≠ 0 →
      ‖F j t k o z * lensMatrix P D j t k o z * (outer C j z)⁻¹ - M (gapPhase C j) t o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ z‖ ≤ ε
  inverse_limit : ∀ K : Set ℂ, IsCompact K → K ⊆ U \ marked C →
    ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
    ∀ o z, z ∈ K → z.im ≠ 0 →
      ‖(F j t k o z * lensMatrix P D j t k o z * (outer C j z)⁻¹)⁻¹ -
        (M (gapPhase C j) t o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ z)⁻¹‖ ≤ ε

/-- A finite shrunk cover, with local frames on larger open sets. Distinct larger charts
never contain the same marked point, so all closed overlaps avoid the marked points. -/
structure Charts (P : Parameters) (C : Curve P) (δ : ℝ) (D : Lenses) where
  count : ℕ
  cover : Cover (Fin count)
  large : Fin count → Set ℂ
  chart : ∀ i, Local P C δ D (large i)
  subordinate : ∀ i, closure (cover.U i) ⊆ large i
  bounded : ∀ i, i ≠ cover.top → IsBounded (cover.U i)
  marked_unique : ∀ z ∈ marked C, ∀ i j, z ∈ large i → z ∈ large j → i = j
  V : Fin count → Set ℂ
  closed_V : ∀ i, IsClosed (V i)
  V_subset : ∀ i, V i ⊆ cover.U i
  V_cover : ∀ z, ∃ i, z ∈ interior (V i)
  V_bounded : ∀ i, i ≠ cover.top → IsBounded (V i)
  V_top : V cover.top ∈ cobounded ℂ

/-- Homogeneous uniqueness for the actual limiting weights on one closed arc. -/
def Regular {P : Parameters} (C : Curve P) (θ L : ℝ) : Prop :=
  ∀ o : Offset P, ∀ parity : Fin 2, ∀ κ : ℂ, ‖κ‖ = 1 →
    ∀ φ ∈ Icc θ (θ + L), ∀ f : Fin 4 → ℂ → ℂ,
      C.toEnds.LimitRow ((offset P o).n : ℤ) (weights P o parity κ (Complex.exp (φ * Complex.I))) f →
      ∀ z a, z.im ≠ 0 → f a z = 0

/-- The output of compactness, expressed in physical solution coordinates. -/
def ChartBounds {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) (θ L : ℝ) : Prop :=
  ∃ B : ℝ, ∀ᶠ j : ℕ in atTop, ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ,
    ‖k‖ ≤ Real.exp (-δ * j) → ∀ o : Offset P,
      (∀ v, Beta.IsRow (Beta.tuple P j o) (Complex.exp (φ * Complex.I)) k 0 v →
        ∀ z : ℂ, z.im ≠ 0 → v z = 0) ∧
      ∀ Y : ℂ → Mat, Beta.IsSol (Beta.tuple P j o) (Complex.exp (φ * Complex.I)) k Y →
        ∀ i, ∀ z ∈ X.V i, z.im ≠ 0 →
          let H := outerConstant C j * Y z * ((X.chart i).F j (Complex.exp (φ * Complex.I)) k o z)⁻¹
          IsUnit H ∧ ‖H‖ ≤ B ∧ ‖H⁻¹‖ ≤ B

noncomputable def simplePoint {P : Parameters} (C : Curve P) : Fin 6 → ℝ :=
  ![C.uL, C.cb, C.s₁, C.s₂, C.m₁, C.m₂]

def simplePair : Fin 6 → Fin 4 × Fin 4 := ![(0, 2), (0, 1), (2, 3), (2, 3), (0, 2), (0, 2)]
end Solves
end CatalanCore.Uniform.Decay.Machine.RH












