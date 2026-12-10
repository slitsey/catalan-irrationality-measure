module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Polynomial.Monic

@[expose] public section

/-!# Division-free determinant (Samuelson-Berkowitz) with a proof against `Matrix.det`

DF05 pw-cluster. The determinant of `W`'s Sylvester-type matrices is computed by `n^4` ring operations
and no division. The algorithm runs on a type `α` with raw operations (`Add`, `Mul`, `Neg`, `Zero`, `One`
and no laws) and is proved correct through an evaluation `ev : α → R` into a commutative ring that
respects the operations.

The algebra (Part 1) is over a commutative ring `R`:
`charpoly B = (X - B₀₀) charpoly M - Σ_i q_i Σ_{a<i} X^a (r M^{i-1-a} c)`, with `B = [[B₀₀, r], [c, M]]`
and `q = charpoly M` (Cayley-Hamilton gives `adj (X - M) = Σ_i q_i Σ_{a<i} X^a M^{i-1-a}`).
-/
namespace CatalanCore.Uniform.Decay.Machine.Berkowitz

open Polynomial Matrix Finset

section Algebra

variable {S : Type*} [CommRing S]

/-- Bordered determinant: `det [[α, r], [c, N]] = α det N - r · adj N · c`. -/
theorem det_bordered {m : ℕ} (K : Matrix (Fin (m + 1)) (Fin (m + 1)) S) :
    K.det = K 0 0 * (K.submatrix Fin.succ Fin.succ).det -
      ∑ t : Fin m, ∑ i : Fin m,
        K 0 t.succ * (K.submatrix Fin.succ Fin.succ).adjugate t i * K i.succ 0 := by
  cases m with
  | zero => simp [Matrix.det_unique]
  | succ n =>
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.det_succ_column_zero (K.submatrix Fin.succ t.succ.succAbove)]
    have hsub : ∀ i : Fin (n + 1),
        (K.submatrix Fin.succ t.succ.succAbove).submatrix i.succAbove Fin.succ =
          (K.submatrix Fin.succ Fin.succ).submatrix i.succAbove t.succAbove := by
      intro i; ext a b; simp [Fin.succ_succAbove_succ]
    simp only [hsub, Matrix.submatrix_apply, Fin.succ_succAbove_zero, Fin.val_succ]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp only [pow_add, pow_succ]
    ring

end Algebra

section Adjugate

variable {R : Type*} [CommRing R] {m : ℕ}

/-- `N` with `C` applied entrywise. -/
noncomputable abbrev cm (N : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R[X] :=
  (C : R →+* R[X]).mapMatrix N

theorem scalar_mul_eq_smul' (r : R[X]) (M : Matrix (Fin m) (Fin m) R[X]) :
    Matrix.scalar (Fin m) r * M = r • M := by
  ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_mul]

/-- Cayley-Hamilton form of the adjugate of the characteristic matrix:
`adj (X - N) = Σ_i q_i Σ_{a<i} X^a N^{i-1-a}`. -/
theorem adjugate_charmatrix_eq [Nontrivial R] (N : Matrix (Fin m) (Fin m) R) :
    (charmatrix N).adjugate =
      ∑ i ∈ range (m + 1), (C (N.charpoly.coeff i)) •
        ∑ a ∈ range i, (X : R[X]) ^ a • (cm N) ^ (i - 1 - a) := by
  set T : Matrix (Fin m) (Fin m) R[X] := Matrix.scalar (Fin m) (X : R[X]) with hT
  set Nx : Matrix (Fin m) (Fin m) R[X] := cm N with hNx
  have hdeg : N.charpoly.natDegree = m :=
    (Matrix.charpoly_natDegree_eq_dim N).trans (Fintype.card_fin m)
  have hc : Commute T Nx := Matrix.scalar_commute _ (fun r' => Commute.all _ _) _
  have hTpow : ∀ a : ℕ, T ^ a = Matrix.scalar (Fin m) ((X : R[X]) ^ a) := by
    intro a; rw [hT, map_pow]
  set D : Matrix (Fin m) (Fin m) R[X] := ∑ i ∈ range (m + 1), (C (N.charpoly.coeff i)) •
        ∑ a ∈ range i, (X : R[X]) ^ a • Nx ^ (i - 1 - a) with hD
  have hG : ∀ i : ℕ, (T - Nx) * ∑ a ∈ range i, (X : R[X]) ^ a • Nx ^ (i - 1 - a) =
      T ^ i - Nx ^ i := by
    intro i
    rw [← hc.mul_geom_sum₂ i]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hTpow, scalar_mul_eq_smul']
  have hmul : (T - Nx) * D = N.charpoly • (1 : Matrix (Fin m) (Fin m) R[X]) := by
    rw [hD, Finset.mul_sum]
    simp_rw [Matrix.mul_smul, hG, smul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i ∈ range (m + 1), (C (N.charpoly.coeff i)) • T ^ i =
        N.charpoly • (1 : Matrix (Fin m) (Fin m) R[X]) := by
      have hq : N.charpoly = ∑ i ∈ range (m + 1), C (N.charpoly.coeff i) * (X : R[X]) ^ i := by
        have h := Polynomial.as_sum_range_C_mul_X_pow N.charpoly
        rwa [hdeg] at h
      conv_rhs => rw [hq]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hTpow]
      refine Matrix.ext fun a b => ?_
      by_cases hab : a = b
      · subst hab; simp [Matrix.scalar_apply]
      · simp [Matrix.scalar_apply, hab]
    have h2 : ∑ i ∈ range (m + 1), (C (N.charpoly.coeff i)) • Nx ^ i = 0 := by
      have hCH := Matrix.aeval_self_charpoly N
      rw [Polynomial.aeval_eq_sum_range' (p := N.charpoly) (n := m + 1) (by omega) N] at hCH
      have := congrArg (fun M => (C : R →+* R[X]).mapMatrix M) hCH
      simp only [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp : Nx ^ i = (C : R →+* R[X]).mapMatrix (N ^ i) := (map_pow _ _ _).symm
      rw [hp]
      refine Matrix.ext fun a b => ?_
      simp
    rw [h1, h2, sub_zero]
  have hadj : N.charpoly • (charmatrix N).adjugate = N.charpoly • D := by
    have e1 : (charmatrix N).adjugate * ((T - Nx) * D) = N.charpoly • (charmatrix N).adjugate := by
      rw [hmul, Matrix.mul_smul, Matrix.mul_one]
    have e2 : ((charmatrix N).adjugate * (T - Nx)) * D = N.charpoly • D := by
      have : (charmatrix N).adjugate * (T - Nx) = N.charpoly • (1 : Matrix (Fin m) (Fin m) R[X]) :=
        Matrix.adjugate_mul _
      rw [this, Matrix.smul_mul, Matrix.one_mul]
    rw [← e1, ← e2, Matrix.mul_assoc]
  have hreg := (Matrix.charpoly_monic N).isRegular
  refine Matrix.ext fun a b => ?_
  have := congrFun (congrFun hadj a) b
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact hreg.left this

/-- `u_l = r M^l c`. -/
def uVal {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (l : ℕ) : R :=
  ∑ t : Fin m, ∑ i : Fin m,
    B 0 t.succ * ((B.submatrix Fin.succ Fin.succ) ^ l) t i * B i.succ 0

theorem sum4_comm {ι κ μ ν M : Type*} [AddCommMonoid M] (s : Finset ι) (t : ι → Finset κ)
    (u : Finset μ) (v : Finset ν) (G : μ → ν → ι → κ → M) :
    ∑ x ∈ u, ∑ y ∈ v, ∑ i ∈ s, ∑ a ∈ t i, G x y i a =
      ∑ i ∈ s, ∑ a ∈ t i, ∑ x ∈ u, ∑ y ∈ v, G x y i a := by
  calc ∑ x ∈ u, ∑ y ∈ v, ∑ i ∈ s, ∑ a ∈ t i, G x y i a
      = ∑ x ∈ u, ∑ i ∈ s, ∑ y ∈ v, ∑ a ∈ t i, G x y i a :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i ∈ s, ∑ x ∈ u, ∑ y ∈ v, ∑ a ∈ t i, G x y i a := Finset.sum_comm
    _ = ∑ i ∈ s, ∑ x ∈ u, ∑ a ∈ t i, ∑ y ∈ v, G x y i a :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i ∈ s, ∑ a ∈ t i, ∑ x ∈ u, ∑ y ∈ v, G x y i a :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The bordered characteristic polynomial. -/
theorem charpoly_bordered [Nontrivial R] {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    B.charpoly = (X - C (B 0 0)) * (B.submatrix Fin.succ Fin.succ).charpoly -
      ∑ i ∈ range (m + 1), ∑ a ∈ range i,
        C ((B.submatrix Fin.succ Fin.succ).charpoly.coeff i) * X ^ a * C (uVal B (i - 1 - a)) := by
  set N : Matrix (Fin m) (Fin m) R := B.submatrix Fin.succ Fin.succ with hN
  have hK : (charmatrix B).submatrix Fin.succ Fin.succ = charmatrix N := by
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij; simp [hN, Matrix.charmatrix_apply]
    · have h2 : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
      simp [hN, Matrix.charmatrix_apply, Matrix.diagonal_apply, hij, h2]
  have h0 : charmatrix B 0 0 = X - C (B 0 0) := by simp [Matrix.charmatrix_apply]
  have hr : ∀ t : Fin m, charmatrix B 0 t.succ = -C (B 0 t.succ) := fun t => by
    simp [Matrix.charmatrix_apply, Matrix.diagonal_apply, (Fin.succ_ne_zero t).symm]
  have hc : ∀ i : Fin m, charmatrix B i.succ 0 = -C (B i.succ 0) := fun i => by
    simp [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.succ_ne_zero i]
  have hdet := det_bordered (charmatrix B)
  rw [hK] at hdet
  have hE : ∀ t i : Fin m, (charmatrix N).adjugate t i =
      ∑ i' ∈ range (m + 1), C (N.charpoly.coeff i') *
        ∑ a ∈ range i', X ^ a * C ((N ^ (i' - 1 - a)) t i) := by
    intro t i
    rw [adjugate_charmatrix_eq N, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hp : (cm N) ^ (i' - 1 - a) = (C : R →+* R[X]).mapMatrix (N ^ (i' - 1 - a)) :=
      (map_pow _ _ _).symm
    rw [Matrix.smul_apply, hp, smul_eq_mul]
    simp
  have key : ∀ t i : Fin m, (-C (B 0 t.succ)) * (charmatrix N).adjugate t i * (-C (B i.succ 0)) =
      ∑ i' ∈ range (m + 1), ∑ a ∈ range i',
        C (N.charpoly.coeff i') * X ^ a * C (B 0 t.succ * (N ^ (i' - 1 - a)) t i * B i.succ 0) := by
    intro t i
    rw [hE]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul]
    ring
  have hsum : ∑ t : Fin m, ∑ i : Fin m,
      (-C (B 0 t.succ)) * (charmatrix N).adjugate t i * (-C (B i.succ 0)) =
      ∑ i' ∈ range (m + 1), ∑ a ∈ range i',
        C (N.charpoly.coeff i') * X ^ a * C (uVal B (i' - 1 - a)) := by
    simp_rw [key]
    rw [sum4_comm (range (m + 1)) range (Finset.univ : Finset (Fin m)) (Finset.univ : Finset (Fin m))
      (fun t i i' a => C (N.charpoly.coeff i') * X ^ a *
        C (B 0 t.succ * (N ^ (i' - 1 - a)) t i * B i.succ 0))]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun a _ => ?_
    rw [uVal, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_sum, Finset.mul_sum]
  show (charmatrix B).det = _
  rw [hdet, h0]
  simp only [hr, hc]
  show _ * (charmatrix N).det - _ = _
  rw [hsum]
  rfl


theorem sum_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m e : ℕ)
    (hz : ∀ i, m < i → f i = 0) (hlow : ∀ i, i ≤ e → f i = 0) :
    ∑ i ∈ range (m + 1), f i = ∑ l ∈ range m, f (e + 1 + l) := by
  have h3 : ∑ i ∈ range (m + 1), f i = ∑ i ∈ range (e + 1 + m), f i := by
    apply Finset.sum_subset
    · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
    · intro i _ hni
      simp only [Finset.mem_range] at hni
      exact hz i (by omega)
  have h4 : ∑ i ∈ range (e + 1), f i = 0 :=
    Finset.sum_eq_zero fun i hi => hlow i (by simp only [Finset.mem_range] at hi; omega)
  rw [h3, Finset.sum_range_add, h4, zero_add]

theorem coeff_double (q : R[X]) (u : ℕ → R) (m e : ℕ) (hbig : ∀ i, m < i → q.coeff i = 0) :
    (∑ i ∈ range (m + 1), ∑ a ∈ range i, C (q.coeff i) * X ^ a * C (u (i - 1 - a))).coeff e =
      ∑ l ∈ range m, u l * q.coeff (e + 1 + l) := by
  rw [Polynomial.finsetSum_coeff]
  have h1 : ∀ i ∈ range (m + 1),
      (∑ a ∈ range i, C (q.coeff i) * X ^ a * C (u (i - 1 - a))).coeff e =
        if e < i then q.coeff i * u (i - 1 - e) else 0 := by
    intro i _
    rw [Polynomial.finsetSum_coeff]
    have h2 : ∀ a ∈ range i, (C (q.coeff i) * X ^ a * C (u (i - 1 - a))).coeff e =
        if e = a then q.coeff i * u (i - 1 - a) else 0 := by
      intro a _
      have : C (q.coeff i) * X ^ a * C (u (i - 1 - a)) =
          C (q.coeff i * u (i - 1 - a)) * X ^ a := by
        rw [map_mul]; ring
      rw [this, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq]
    simp only [Finset.mem_range]
  rw [Finset.sum_congr rfl h1]
  rw [sum_shift (fun i => if e < i then q.coeff i * u (i - 1 - e) else 0) m e
    (fun i hi => by rw [hbig i hi]; simp) (fun i hi => if_neg (by omega))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [if_pos (by omega)]
  have : e + 1 + l - 1 - e = l := by omega
  rw [this, mul_comm]

/-- `q_{e-1}`, and `0` at `e = 0`. -/
def shiftC (q : R[X]) : ℕ → R
  | 0 => 0
  | e' + 1 => q.coeff e'

/-- Coefficientwise form: with `q = charpoly M`, the coefficient `e` of `charpoly B` is
`q_{e-1} - B₀₀ q_e - Σ_{l<m} u_l q_{e+1+l}` (`q_{-1} := 0`). -/
theorem coeff_charpoly_bordered [Nontrivial R] {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (e : ℕ) :
    B.charpoly.coeff e =
      shiftC (B.submatrix Fin.succ Fin.succ).charpoly e -
        B 0 0 * (B.submatrix Fin.succ Fin.succ).charpoly.coeff e -
        ∑ l ∈ range m, uVal B l * (B.submatrix Fin.succ Fin.succ).charpoly.coeff (e + 1 + l) := by
  have hdeg : (B.submatrix Fin.succ Fin.succ).charpoly.natDegree = m :=
    (Matrix.charpoly_natDegree_eq_dim _).trans (Fintype.card_fin m)
  have hbig : ∀ i, m < i → (B.submatrix Fin.succ Fin.succ).charpoly.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hX : ((X : R[X]) * (B.submatrix Fin.succ Fin.succ).charpoly).coeff e =
      shiftC (B.submatrix Fin.succ Fin.succ).charpoly e := by
    cases e with
    | zero => simp [shiftC]
    | succ e' => simp [shiftC, Polynomial.coeff_X_mul]
  rw [charpoly_bordered B, Polynomial.coeff_sub, sub_mul, Polynomial.coeff_sub,
    coeff_double _ (uVal B) m e hbig, Polynomial.coeff_C_mul, hX]

end Adjugate


section Algorithm

variable {α : Type} [Zero α] [One α] [Add α] [Mul α] [Neg α]

/-- `Σ_{j<k} f j * v_j` (`v_j := 0` beyond the list). -/
def dotAux (f : ℕ → α) (v : List α) : ℕ → α
  | 0 => 0
  | k + 1 => dotAux f v k + f k * v.getD k 0

/-- `v ↦ M v` for the block `M = A (o+1+i) (o+1+j)`, `i, j < m`. -/
def matVec (A : ℕ → ℕ → α) (o m : ℕ) (v : List α) : List α :=
  (List.range m).map fun i => dotAux (fun k => A (o + 1 + i) (o + 1 + k)) v m

/-- `u_i = r M^i c` for `i < l`, by iterating `matVec` once per step. -/
def uSeq (A : ℕ → ℕ → α) (o m : ℕ) : ℕ → List α → List α
  | 0, _ => []
  | l + 1, v => dotAux (fun j => A o (o + 1 + j)) v m :: uSeq A o m l (matVec A o m v)

/-- Shift by one place: `c_{e-1}`, `0` at `e = 0`. -/
def shiftD (c : List α) : ℕ → α
  | 0 => 0
  | e + 1 => c.getD e 0

/-- Ascending coefficients of the characteristic polynomial of the principal block of size `k` at
offset `o` of `A`. -/
def charL (A : ℕ → ℕ → α) : ℕ → ℕ → List α
  | 0, _ => [1]
  | m + 1, o =>
    let c := charL A m (o + 1)
    let u := uSeq A o m m ((List.range m).map fun i => A (o + 1 + i) o)
    (List.range (m + 2)).map fun e =>
      (shiftD c e + -(A o o * c.getD e 0)) + dotAux (fun l => -(u.getD l 0)) (c.drop (e + 1)) m

/-- The determinant of the `n × n` block at the origin: `(-1)^n` times the constant coefficient. -/
def detB (A : ℕ → ℕ → α) (n : ℕ) : α :=
  if n % 2 = 0 then (charL A n 0).getD 0 0 else -((charL A n 0).getD 0 0)

/-- `ev` respects the raw operations. -/
structure IsEv {R : Type*} [CommRing R] (ev : α → R) : Prop where
  zero : ev 0 = 0
  one : ev 1 = 1
  add : ∀ a b, ev (a + b) = ev a + ev b
  mul : ∀ a b, ev (a * b) = ev a * ev b
  neg : ∀ a, ev (-a) = - ev a

variable {R : Type*} [CommRing R] (ev : α → R)

/-- The evaluated block. -/
def Mat (A : ℕ → ℕ → α) (o k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => ev (A (o + i) (o + j))

/-- The list `v` represents the vector `w`. -/
def Rep {m : ℕ} (v : List α) (w : Fin m → R) : Prop := ∀ i : Fin m, ev (v.getD i 0) = w i

theorem getD_map_range {β : Type*} (f : ℕ → β) (d : β) (m i : ℕ) (hi : i < m) :
    ((List.range m).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_map_range_ge {β : Type*} (f : ℕ → β) (d : β) (m i : ℕ) (hi : m ≤ i) :
    ((List.range m).map f).getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range, Nat.not_lt.mpr hi]

theorem getD_drop (c : List α) (n l : ℕ) : (c.drop n).getD l 0 = c.getD (n + l) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

variable {ev}

theorem ev_dotAux (h : IsEv ev) (f : ℕ → α) (v : List α) (k : ℕ) :
    ev (dotAux f v k) = ∑ j ∈ range k, ev (f j) * ev (v.getD j 0) := by
  induction k with
  | zero => simp [dotAux, h.zero]
  | succ k ih => simp [dotAux, h.add, h.mul, ih, Finset.sum_range_succ]

theorem matVec_rep (h : IsEv ev) (A : ℕ → ℕ → α) (o m : ℕ) (v : List α) (w : Fin m → R)
    (hv : Rep ev v w) : Rep ev (matVec A o m v) ((Mat ev A (o + 1) m) *ᵥ w) := by
  intro i
  rw [matVec, getD_map_range _ _ _ _ i.2, ev_dotAux h, Finset.sum_range]
  simp only [Matrix.mulVec, dotProduct, Mat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hv j]

theorem uSeq_spec (h : IsEv ev) (A : ℕ → ℕ → α) (o m : ℕ) : ∀ (l : ℕ) (v : List α)
    (w : Fin m → R), Rep ev v w → ∀ i, i < l →
    ev ((uSeq A o m l v).getD i 0) =
      ∑ j : Fin m, ev (A o (o + 1 + j)) * (((Mat ev A (o + 1) m) ^ i) *ᵥ w) j := by
  intro l
  induction l with
  | zero => intro v w hv i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ l ih =>
    intro v w hv i hi
    cases i with
    | zero =>
      simp only [uSeq, List.getD_cons_zero]
      rw [ev_dotAux h, Finset.sum_range]
      simp only [pow_zero, Matrix.one_mulVec]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hv j]
    | succ i =>
      simp only [uSeq, List.getD_cons_succ]
      rw [ih (matVec A o m v) _ (matVec_rep h A o m v w hv) i (by omega), pow_succ,
        ← Matrix.mulVec_mulVec]

theorem charL_spec [Nontrivial R] (h : IsEv ev) (A : ℕ → ℕ → α) : ∀ (k o e : ℕ),
    ev ((charL A k o).getD e 0) = ((Mat ev A o k).charpoly).coeff e := by
  intro k
  induction k with
  | zero =>
    intro o e
    simp only [charL]
    rw [Matrix.charpoly_isEmpty]
    cases e with
    | zero => simp [h.one]
    | succ e =>
      rw [Polynomial.coeff_one]
      simp [h.zero]
  | succ m ih =>
    intro o e
    set B : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Mat ev A o (m + 1) with hB
    have hsub : B.submatrix Fin.succ Fin.succ = Mat ev A (o + 1) m := by
      refine Matrix.ext fun i j => ?_
      simp only [hB, Mat, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ]
      rw [show o + ((i : ℕ) + 1) = o + 1 + (i : ℕ) by omega,
        show o + ((j : ℕ) + 1) = o + 1 + (j : ℕ) by omega]
    have hB00 : B 0 0 = ev (A o o) := by
      simp [hB, Mat]
    have hB0 : ∀ t : Fin m, B 0 t.succ = ev (A o (o + 1 + t)) := fun t => by
      simp only [hB, Mat, Matrix.of_apply, Fin.val_zero, Fin.val_succ, add_zero]
      rw [show o + ((t : ℕ) + 1) = o + 1 + (t : ℕ) by omega]
    have hBc : ∀ i : Fin m, B i.succ 0 = ev (A (o + 1 + i) o) := fun i => by
      simp only [hB, Mat, Matrix.of_apply, Fin.val_zero, Fin.val_succ, add_zero]
      rw [show o + ((i : ℕ) + 1) = o + 1 + (i : ℕ) by omega]
    have hdeg : B.charpoly.natDegree = m + 1 :=
      (Matrix.charpoly_natDegree_eq_dim B).trans (Fintype.card_fin (m + 1))
    by_cases he : e < m + 2
    · rw [coeff_charpoly_bordered B e, hsub, hB00]
      simp only [charL]
      rw [getD_map_range _ _ _ _ he, h.add, h.add, h.neg, h.mul]
      have hshift : ev (shiftD (charL A m (o + 1)) e) =
          shiftC (Mat ev A (o + 1) m).charpoly e := by
        cases e with
        | zero => simp [shiftD, shiftC, h.zero]
        | succ e' => simp only [shiftD, shiftC]; exact ih (o + 1) e'
      have hu : ∀ j, j < m →
          ev ((uSeq A o m m ((List.range m).map fun i => A (o + 1 + i) o)).getD j 0) = uVal B j := by
        intro j hj
        rw [uSeq_spec h A o m m _ (fun i => ev (A (o + 1 + i) o)) (fun i => by
          rw [getD_map_range _ _ _ _ i.2]) j hj, uVal, hsub]
        simp only [hB0, hBc, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
        simp only [Mat]
        ring
      have hD : ev (dotAux (fun l => -((uSeq A o m m
            ((List.range m).map fun i => A (o + 1 + i) o)).getD l 0))
            ((charL A m (o + 1)).drop (e + 1)) m) =
          -∑ l ∈ range m, uVal B l * (Mat ev A (o + 1) m).charpoly.coeff (e + 1 + l) := by
        rw [ev_dotAux h, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [h.neg, hu l (Finset.mem_range.mp hl), neg_mul, getD_drop, ih (o + 1) (e + 1 + l)]
      rw [hshift, hD, ih (o + 1) e]
      ring
    · have h0 : (charL A (m + 1) o).getD e 0 = 0 := by
        simp only [charL]
        exact getD_map_range_ge _ _ _ _ (by omega)
      rw [h0, h.zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem detB_spec [Nontrivial R] (h : IsEv ev) (A : ℕ → ℕ → α) (n : ℕ) :
    ev (detB A n) = (Mat ev A 0 n).det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, ← charL_spec h A n 0 0]
  unfold detB
  rcases Nat.even_or_odd n with hn | hn
  · rw [if_pos (Nat.even_iff.mp hn), hn.neg_one_pow, one_mul]
  · rw [if_neg (by have := Nat.odd_iff.mp hn; omega), hn.neg_one_pow, h.neg]; ring

end Algorithm

end CatalanCore.Uniform.Decay.Machine.Berkowitz
