module

public import CatalanCore.Uniform.Content.Generic.UR.MinorRel
public import CatalanCore.Uniform.Content.Generic.UR.Classes

@[expose] public section

/-!
# The rung distribution of a p-class (shared object of the local rows)

Schema §3 (R2): the local datum `δ(C)` of a p-class is mapped to a **rung list**.  The relation between
a class matrix `H_C` and its rung list is the determinantal form the papers prove ([F1] Thm 3.1 and A4
give partial-sum bounds, [RM] Thm I.1 / G-LG (b) the union of the local elementary divisors):

`RungRel v l H`: every `j × j` minor of `H` is `0` or has valuation at least the sum of some `j` of the
rungs `l` (`UR/MinorRel`: `MinorRel`).  It is closed under integral changes of the test basis
(`MinorRelOn.mul_integral`) and under pooling (`RungRel.pooled`, Laplace expansion of `det (A + B)`), so
the pooled rung list of a sum of class matrices is the sigma-union of the class lists and
`v (det Σ_C H_C) ≥` the sum of the `h` smallest pooled rungs (`RungRel.pooled_det_ge`, the local–global
ladder).  No row theorem is assumed here: a row is a guard and a rung list (`LocalRow`), and each row
module proves, for the real class matrix of `UR/LocalForm`, that every class whose datum satisfies the
guard has `RungRel v (rungs) (class matrix)`.

* `rcnt`, `rsum` (the closed counts `n(v)`, `s(v)` that WF reads), the arithmetic lists `lin`
  (`e + 2i`, rows L1, L3) and `lin2` (`e + 1 + 4⌊i/2⌋`, row L2) with their closed counts and sums.
* the datum fields every row reads: `level` (`e = net order − J`), `dim` (pole slots `d(β) = Σ P(y)`),
  `listLen` (truncation at the class rank, [F1] A5), `cumCounts` and `Parity` (window counts).
-/

namespace CatalanCore.Uniform.Content.Generic.UR

/-! ### Rung lists: counts and sums -/

/-- `n(v)`: the number of rungs `≤ v`. -/
def rcnt (l : List ℤ) (v : ℤ) : ℕ := (l.filter fun r => decide (r ≤ v)).length

/-- `s(v)`: the sum of the rungs `≤ v`. -/
def rsum (l : List ℤ) (v : ℤ) : ℤ := (l.filter fun r => decide (r ≤ v)).sum

@[simp] lemma rcnt_nil (v : ℤ) : rcnt [] v = 0 := rfl

@[simp] lemma rsum_nil (v : ℤ) : rsum [] v = 0 := rfl

lemma rcnt_append (l l' : List ℤ) (v : ℤ) : rcnt (l ++ l') v = rcnt l v + rcnt l' v := by
  simp [rcnt, List.filter_append]

lemma rsum_append (l l' : List ℤ) (v : ℤ) : rsum (l ++ l') v = rsum l v + rsum l' v := by
  simp [rsum, List.filter_append]

lemma rcnt_singleton (a v : ℤ) : rcnt [a] v = if a ≤ v then 1 else 0 := by
  unfold rcnt
  by_cases h : a ≤ v <;> simp [h]

lemma rsum_singleton (a v : ℤ) : rsum [a] v = if a ≤ v then a else 0 := by
  unfold rsum
  by_cases h : a ≤ v <;> simp [h]

lemma rcnt_replicate_zero (m : ℕ) (v : ℤ) :
    rcnt (List.replicate m 0) v = if 0 ≤ v then m else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, show ((0 : ℤ) :: List.replicate m 0) = [0] ++ List.replicate m 0 from rfl,
      rcnt_append, ih, rcnt_singleton]
    by_cases h : 0 ≤ v <;> simp [h] <;> omega

lemma rsum_replicate_zero (m : ℕ) (v : ℤ) : rsum (List.replicate m 0) v = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, show ((0 : ℤ) :: List.replicate m 0) = [0] ++ List.replicate m 0 from rfl,
      rsum_append, ih, rsum_singleton]
    by_cases h : 0 ≤ v <;> simp [h]

/-- The list `a 0, …, a (m-1)`. -/
def ariL (a : ℕ → ℤ) (m : ℕ) : List ℤ := (List.range m).map a

lemma ariL_succ (a : ℕ → ℤ) (m : ℕ) : ariL a (m + 1) = ariL a m ++ [a m] := by
  simp [ariL, List.range_succ]

@[simp] lemma length_ariL (a : ℕ → ℤ) (m : ℕ) : (ariL a m).length = m := by simp [ariL]

lemma rcnt_ariL_succ (a : ℕ → ℤ) (m : ℕ) (v : ℤ) :
    rcnt (ariL a (m + 1)) v = rcnt (ariL a m) v + if a m ≤ v then 1 else 0 := by
  rw [ariL_succ, rcnt_append, rcnt_singleton]

lemma rsum_ariL_succ (a : ℕ → ℤ) (m : ℕ) (v : ℤ) :
    rsum (ariL a (m + 1)) v = rsum (ariL a m) v + if a m ≤ v then a m else 0 := by
  rw [ariL_succ, rsum_append, rsum_singleton]

lemma take_ariL (a : ℕ → ℤ) (c m : ℕ) : (ariL a m).take c = ariL a (min c m) := by
  unfold ariL
  rw [← List.map_take, List.take_range]

lemma getElem_ariL (a : ℕ → ℤ) (m i : ℕ) (h : i < (ariL a m).length) : (ariL a m)[i] = a i := by
  simp [ariL]

/-- The rungs `e + 2i`, `i < m` (row L1, and the base list of L3). -/
def lin (e : ℤ) (m : ℕ) : List ℤ := ariL (fun i : ℕ => e + 2 * (i : ℤ)) m


/-- The rungs `e + 4i`, `i < m` (the ramified class `0` of a reflected family, [F1] Thm 3.1(7)). -/
def lin4 (e : ℤ) (m : ℕ) : List ℤ := ariL (fun i : ℕ => e + 4 * (i : ℤ)) m

/-- Closed count of the `lin4` list: `n(v) = min(m, ⌊(v − e)/4⌋ + 1)₊`. -/
theorem rcnt_lin4 (e : ℤ) (m : ℕ) (v : ℤ) :
    rcnt (lin4 e m) v = min m ((v - e) / 4 + 1).toNat := by
  induction m with
  | zero => simp [lin4, ariL]
  | succ m ih =>
    have ih' : rcnt (ariL (fun i : ℕ => e + 4 * (i : ℤ)) m) v = min m ((v - e) / 4 + 1).toNat := ih
    show rcnt (ariL (fun i : ℕ => e + 4 * (i : ℤ)) (m + 1)) v = _
    rw [rcnt_ariL_succ, ih']
    split_ifs with h <;> omega

/-- Closed sum of the `lin4` list: `s(v) = k e + 2 k (k − 1)`, `k = n(v)`. -/
theorem rsum_lin4 (e : ℤ) (m : ℕ) (v : ℤ) :
    rsum (lin4 e m) v = (min m ((v - e) / 4 + 1).toNat : ℕ) * e
      + 2 * ((min m ((v - e) / 4 + 1).toNat : ℕ) * ((min m ((v - e) / 4 + 1).toNat : ℕ) - 1 : ℤ)) := by
  induction m with
  | zero => simp [lin4, ariL]
  | succ m ih =>
    have ih' : rsum (ariL (fun i : ℕ => e + 4 * (i : ℤ)) m) v = (min m ((v - e) / 4 + 1).toNat : ℕ) * e
      + 2 * ((min m ((v - e) / 4 + 1).toNat : ℕ) * ((min m ((v - e) / 4 + 1).toNat : ℕ) - 1 : ℤ)) := ih
    show rsum (ariL (fun i : ℕ => e + 4 * (i : ℤ)) (m + 1)) v = _
    rw [rsum_ariL_succ, ih']
    by_cases h : e + 4 * (m : ℤ) ≤ v
    · have h1 : min m ((v - e) / 4 + 1).toNat = m := by omega
      have h2 : min (m + 1) ((v - e) / 4 + 1).toNat = m + 1 := by omega
      rw [if_pos h, h1, h2]
      push_cast
      ring
    · have h1 : min m ((v - e) / 4 + 1).toNat = min (m + 1) ((v - e) / 4 + 1).toNat := by omega
      rw [if_neg h]
      simp [h1]

/-- The double rungs `e + 1 + 4⌊i/2⌋`, `i < m` (row L2). -/
def lin2 (e : ℤ) (m : ℕ) : List ℤ := ariL (fun i : ℕ => e + 1 + 4 * ((i / 2 : ℕ) : ℤ)) m

/-- **Closed count of the L1 list**: `n(v) = min(m, ⌊(v − e)/2⌋ + 1)₊`. -/
theorem rcnt_lin (e : ℤ) (m : ℕ) (v : ℤ) :
    rcnt (lin e m) v = min m ((v - e) / 2 + 1).toNat := by
  induction m with
  | zero => simp [lin, ariL]
  | succ m ih =>
    have ih' : rcnt (ariL (fun i : ℕ => e + 2 * (i : ℤ)) m) v = min m ((v - e) / 2 + 1).toNat := ih
    show rcnt (ariL (fun i : ℕ => e + 2 * (i : ℤ)) (m + 1)) v = _
    rw [rcnt_ariL_succ, ih']
    split_ifs with h <;> omega

/-- **Closed sum of the L1 list**: `s(v) = k e + k(k−1)` with `k = n(v)`. -/
theorem rsum_lin (e : ℤ) (m : ℕ) (v : ℤ) :
    rsum (lin e m) v = (min m ((v - e) / 2 + 1).toNat : ℕ) * e
      + (min m ((v - e) / 2 + 1).toNat : ℕ) * ((min m ((v - e) / 2 + 1).toNat : ℕ) - 1 : ℤ) := by
  induction m with
  | zero => simp [lin, ariL]
  | succ m ih =>
    have ih' : rsum (ariL (fun i : ℕ => e + 2 * (i : ℤ)) m) v = (min m ((v - e) / 2 + 1).toNat : ℕ) * e
      + (min m ((v - e) / 2 + 1).toNat : ℕ) * ((min m ((v - e) / 2 + 1).toNat : ℕ) - 1 : ℤ) := ih
    show rsum (ariL (fun i : ℕ => e + 2 * (i : ℤ)) (m + 1)) v = _
    rw [rsum_ariL_succ, ih']
    by_cases h : e + 2 * (m : ℤ) ≤ v
    · have h1 : min m ((v - e) / 2 + 1).toNat = m := by omega
      have h2 : min (m + 1) ((v - e) / 2 + 1).toNat = m + 1 := by omega
      rw [if_pos h, h1, h2]
      push_cast
      ring
    · have h1 : min m ((v - e) / 2 + 1).toNat = min (m + 1) ((v - e) / 2 + 1).toNat := by omega
      rw [if_neg h]
      simp [h1]

/-- The closed sum of the first `k` L2 rungs: `2(q(e+1) + 2q(q−1)) + (k mod 2)(e + 1 + 4q)`, `q = ⌊k/2⌋`. -/
def s2 (e : ℤ) (k : ℕ) : ℤ :=
  2 * (((k / 2 : ℕ) : ℤ) * (e + 1) + 2 * ((k / 2 : ℕ) : ℤ) * (((k / 2 : ℕ) : ℤ) - 1))
    + ((k % 2 : ℕ) : ℤ) * (e + 1 + 4 * ((k / 2 : ℕ) : ℤ))

lemma s2_succ (e : ℤ) (k : ℕ) : s2 e (k + 1) = s2 e k + (e + 1 + 4 * ((k / 2 : ℕ) : ℤ)) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h1 : (k + 1) / 2 = k / 2 := by omega
    have h2 : (k + 1) % 2 = 1 := by omega
    simp only [s2, h1, h2, h]
    push_cast
    ring
  · have h1 : (k + 1) / 2 = k / 2 + 1 := by omega
    have h2 : (k + 1) % 2 = 0 := by omega
    simp only [s2, h1, h2, h]
    push_cast
    ring

/-- The number of L2 rungs `≤ v` (untruncated): `2(⌊(v − e − 1)/4⌋ + 1)` if `v ≥ e + 1`, else `0`. -/
def k2 (e v : ℤ) : ℕ := if v < e + 1 then 0 else (2 * ((v - e - 1) / 4 + 1)).toNat

/-- **Closed count of the L2 list**: `n(v) = min(m, k2)`. -/
theorem rcnt_lin2 (e : ℤ) (m : ℕ) (v : ℤ) : rcnt (lin2 e m) v = min m (k2 e v) := by
  induction m with
  | zero => simp [lin2, ariL]
  | succ m ih =>
    have ih' : rcnt (ariL (fun i : ℕ => e + 1 + 4 * ((i / 2 : ℕ) : ℤ)) m) v = min m (k2 e v) := ih
    show rcnt (ariL (fun i : ℕ => e + 1 + 4 * ((i / 2 : ℕ) : ℤ)) (m + 1)) v = _
    rw [rcnt_ariL_succ, ih']
    unfold k2
    split_ifs <;> omega

/-- **Closed sum of the L2 list**: `s(v) = s2 e (min m k2)`. -/
theorem rsum_lin2 (e : ℤ) (m : ℕ) (v : ℤ) : rsum (lin2 e m) v = s2 e (min m (k2 e v)) := by
  induction m with
  | zero => simp [lin2, ariL, s2]
  | succ m ih =>
    have ih' : rsum (ariL (fun i : ℕ => e + 1 + 4 * ((i / 2 : ℕ) : ℤ)) m) v
        = s2 e (min m (k2 e v)) := ih
    show rsum (ariL (fun i : ℕ => e + 1 + 4 * ((i / 2 : ℕ) : ℤ)) (m + 1)) v = _
    rw [rsum_ariL_succ, ih']
    by_cases h : e + 1 + 4 * ((m / 2 : ℕ) : ℤ) ≤ v
    · have h1 : min m (k2 e v) = m := by unfold k2; split_ifs <;> omega
      have h2 : min (m + 1) (k2 e v) = m + 1 := by unfold k2; split_ifs <;> omega
      rw [if_pos h, h1, h2, s2_succ]
    · have h1 : min m (k2 e v) = min (m + 1) (k2 e v) := by unfold k2; split_ifs <;> omega
      rw [if_neg h]
      simp [h1]

/-! ### The rung relation of a class matrix, pooling and the ladder -/

section Rel

variable {K : Type*} [Field K]

/-- **The relation between a class matrix and its rung list** (the determinantal form of [F1] Thm 3.1 /
A4 and of [RM] Thm I.1): every `j × j` minor is `0` or has valuation at least the sum of some `j` rungs.
It replaces the exact factorisation `H = P diag(ϖ^a) Q`, which the papers do not prove for L1 and L3. -/
def RungRel (v : AddValuation K (WithTop ℤ)) {m n : Type*} (l : List ℤ) (H : Matrix m n K) : Prop :=
  MinorRel v (fun i : Fin l.length => l.get i) H


/-- Rung relations transfer along an equivalence of the rung index. -/
theorem MinorRel.of_equiv {v : AddValuation K (WithTop ℤ)} {m n ι ι' : Type*} (e : ι ≃ ι')
    {a : ι → ℤ} {a' : ι' → ℤ} (hae : ∀ i, a' (e i) = a i) {H : Matrix m n K}
    (h : MinorRel v a H) : MinorRel v a' H := by
  intro j f g
  rcases h j f g with h0 | ⟨S, hS, -, hv⟩
  · exact Or.inl h0
  · refine Or.inr ⟨S.map e.toEmbedding, by simp [hS], fun _ _ => trivial, ?_⟩
    rw [Finset.sum_map]
    simpa [hae] using hv

/-- The rung relation with the L1 list `lin e k` (the rungs `e + 2i`, `i < k`). -/
theorem rungRel_lin {v : AddValuation K (WithTop ℤ)} {m n : Type*} (e : ℤ) (k : ℕ)
    {H : Matrix m n K} (h : MinorRel v (fun i : Fin k => e + 2 * ((i : ℕ) : ℤ)) H) :
    RungRel v (lin e k) H :=
  MinorRel.of_equiv (finCongr (by simp [lin, ariL] : k = (lin e k).length)) (fun i => by
    show (lin e k).get (finCongr _ i) = _
    simp [lin, ariL] <;> rfl) h


/-- The rung relation with the ramified list `lin4 e k` (the rungs `e + 4i`, `i < k`). -/
theorem rungRel_lin4 {v : AddValuation K (WithTop ℤ)} {m n : Type*} (e : ℤ) (k : ℕ)
    {H : Matrix m n K} (h : MinorRel v (fun i : Fin k => e + 4 * ((i : ℕ) : ℤ)) H) :
    RungRel v (lin4 e k) H :=
  MinorRel.of_equiv (finCongr (by simp [lin4, ariL] : k = (lin4 e k).length)) (fun i => by
    show (lin4 e k).get (finCongr _ i) = _
    simp [lin4, ariL] <;> rfl) h

/-- The pooled rung index of a family of rung lists: the sigma-union. -/
abbrev RungIdx {s : Type*} (l : s → List ℤ) := Σ t, Fin (l t).length

/-- The rung at an index of the pooled list. -/
def RungIdx.rung {s : Type*} (l : s → List ℤ) (x : RungIdx l) : ℤ := (l x.1).get x.2

/-- **Pooling (UR step 2).**  If each class matrix `H t` has the relation with its rung list `l t`, the
sum has the relation on the sigma-union of the lists (supported on the classes in `u`): the elementary
divisors below the critical level are the union of the local ones. -/
theorem RungRel.pooled {v : AddValuation K (WithTop ℤ)} {s m : Type*} [DecidableEq s] [Fintype m]
    [DecidableEq m] (l : s → List ℤ) (H : s → Matrix m m K) (u : Finset s)
    (h : ∀ t ∈ u, RungRel v (l t) (H t)) :
    MinorRelOn v (fun x : RungIdx l => x.1 ∈ u) (RungIdx.rung l) (∑ t ∈ u, H t) := by
  have := MinorRelOn.finsum (v := v) (RungIdx.rung l) (fun t (x : RungIdx l) => x.1 = t)
    (fun t t' hne i hi hi' => hne (hi.symm.trans hi')) H u fun t ht => by
      intro j f g
      rcases h t ht j f g with h0 | ⟨S, hS, -, hv⟩
      · exact Or.inl h0
      · refine Or.inr ⟨S.map ⟨fun i : Fin (l t).length => (⟨t, i⟩ : RungIdx l), fun i i' hii => by
          simpa using hii⟩, by simp [hS], fun x hx => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
            rfl, ?_⟩
        rw [Finset.sum_map]
        exact hv
  refine this.weaken fun x hx => ?_
  obtain ⟨t, ht, hxt⟩ := hx
  exact hxt ▸ ht

/-- **The local–global ladder.**  `v (det Σ_C H_C) ≥` the sum of the `h` smallest pooled rungs
(any `S` of `h` pooled rungs of minimal sum). -/
theorem RungRel.pooled_det_ge {v : AddValuation K (WithTop ℤ)} {s m : Type*} [DecidableEq s]
    [Fintype m] [DecidableEq m] (l : s → List ℤ) (H : s → Matrix m m K) (u : Finset s)
    (h : ∀ t ∈ u, RungRel v (l t) (H t)) (S : Finset (RungIdx l))
    (hS : S.card = Fintype.card m)
    (hmin : ∀ T : Finset (RungIdx l), (∀ x ∈ T, x.1 ∈ u) → T.card = S.card →
      ∑ x ∈ S, RungIdx.rung l x ≤ ∑ x ∈ T, RungIdx.rung l x) :
    ((∑ x ∈ S, RungIdx.rung l x : ℤ) : WithTop ℤ) ≤ v (∑ t ∈ u, H t).det :=
  MinorRelOn.det_ge (RungRel.pooled l H u h) S hS hmin

end Rel

/-! ### The datum fields read by the rows -/

/-- The level `e = (net order) − J` of a class (the first rung of L1). -/
def NodeDatum.level (d : NodeDatum) : ℤ := d.netOrder - d.J

/-- The class rank `d(β) = Σ_y P(y)`, the sum of the pole orders of the class nodes ([F1] A5). -/
def NodeDatum.dim (d : NodeDatum) : ℕ := d.poleOrder.toNat

/-- The number of rungs listed at test size `h`: all `h`, or at most the class rank when the family
truncates at the class rank ([F1] A5). -/
def listLen (F : NodeFamily) (d : NodeDatum) (h : ℕ) : ℕ :=
  if F.truncateAtDim then min h d.dim else h

/-- The cumulative node counts `c_T(β) = #{y ∈ C : y ≤ T}` at the right ends `T` of the windows. -/
def NodeDatum.cumCounts (d : NodeDatum) : List ℕ := ((d.wins.map Win.cnt).scanl (· + ·) 0).tail

/-- Every window of the datum starts above `0` (the least order threshold is positive). -/
def NodeDatum.lowPos (d : NodeDatum) : Prop := ∀ w ∈ d.wins, 0 < w.lo

instance (d : NodeDatum) : Decidable d.lowPos := by
  unfold NodeDatum.lowPos
  infer_instance

/-- The cumulative window counts with the right ends of their windows. -/
def NodeDatum.cumPos (d : NodeDatum) : List (ℕ × ℚ) := d.cumCounts.zip (d.wins.map Win.hi)

/-- ([ADD] Prop A.1, [MP] M.1, [F1] Thm 3.1 (6)) the level counts `c_T = #{y ∈ C : 0 < y ≤ T}` at all
positive order thresholds `T` are all even, or all odd with even order at `β`.  The count at the least
threshold is `lowCnt` (it is a level count when `T_min > 0`: `lowPos`); at the later thresholds `T > 0`
it has the parity of `lowCnt + (cumulative window count)` (when `T_min` is a negative start the windows
count the nodes of `(T_min, 0]` as well, which is `lowCnt`).  The start threshold `A₀` (positive or not)
has the same parity type: `startPar = 1` (even count) resp. `0` (odd count). -/
def NodeDatum.Parity (d : NodeDatum) : Prop :=
  ((d.lowPos → d.lowCnt % 2 = 0) ∧ (∀ q ∈ d.cumPos, 0 < q.2 → (d.lowCnt + q.1) % 2 = 0) ∧
      ∀ s ∈ d.startPar, s = 1) ∨
    ((d.lowPos → d.lowCnt % 2 = 1) ∧ (∀ q ∈ d.cumPos, 0 < q.2 → (d.lowCnt + q.1) % 2 = 1) ∧
      (∀ s ∈ d.startPar, s = 0) ∧ d.baseOrder % 2 = 0)

instance (d : NodeDatum) : Decidable d.Parity := by
  unfold NodeDatum.Parity
  infer_instance

/-- **The case conditions of row L2 on the family** (the hypotheses (RS) of [ADD] Prop A.1 besides the
parity of the class): no character, twist none or `z = 1`, and `R` odd.  The total order of the reflected
configuration is `ord 0 + 2 Σ_{j > 0} ord j`, so `R` is odd iff the order at the centre is odd. -/
def NodeFamily.L2Case (F : NodeFamily) : Prop :=
  F.character.isNone = true ∧ (F.twist.bind Coef.val? = none ∨ F.twist.bind Coef.val? = some 1) ∧
    Odd (F.centerOrder.getD 0)

instance (F : NodeFamily) : Decidable F.L2Case := by
  unfold NodeFamily.L2Case
  infer_instance

/-- The rungs of the two generic rows at the level of `d`: L2 on a reflected parity class of an L2-type
family (`F.L2Case`), L1 otherwise. -/
def baseRungs (F : NodeFamily) (d : NodeDatum) (h : ℕ) : List ℤ :=
  if F.reflection = true ∧ d.Parity ∧ F.L2Case then lin2 d.level (listLen F d h)
  else lin d.level (listLen F d h)

/-- The datum fields every row reads are untouched by forgetting the coefficient sums. -/
lemma NodeDatum.netOrder_shape (d : NodeDatum) : d.shape.netOrder = d.netOrder := by
  simp [NodeDatum.shape, NodeDatum.netOrder, Function.comp_def, Win.shape]

lemma NodeDatum.poleOrder_shape (d : NodeDatum) : d.shape.poleOrder = d.poleOrder := by
  simp [NodeDatum.shape, NodeDatum.poleOrder, Function.comp_def, Win.shape]

lemma NodeDatum.poleSlots_shape (d : NodeDatum) : d.shape.poleSlots = d.poleSlots := by
  simp [NodeDatum.shape, NodeDatum.poleSlots, Function.comp_def, Win.shape] <;> rfl

lemma NodeDatum.cumCounts_shape (d : NodeDatum) : d.shape.cumCounts = d.cumCounts := by
  simp [NodeDatum.shape, NodeDatum.cumCounts, Function.comp_def, Win.shape]

lemma NodeDatum.cumPos_shape (d : NodeDatum) : d.shape.cumPos = d.cumPos := by
  unfold NodeDatum.cumPos
  rw [NodeDatum.cumCounts_shape]
  simp [NodeDatum.shape, Function.comp_def, Win.shape]

lemma NodeDatum.lowPos_shape (d : NodeDatum) : d.shape.lowPos ↔ d.lowPos := by
  unfold NodeDatum.lowPos
  simp [NodeDatum.shape, Win.shape]

lemma NodeDatum.parity_shape (d : NodeDatum) : d.shape.Parity ↔ d.Parity := by
  have h1 : d.shape.lowCnt = d.lowCnt := rfl
  have h2 : d.shape.baseOrder = d.baseOrder := rfl
  have h3 : d.shape.startPar = d.startPar := rfl
  unfold NodeDatum.Parity
  rw [h1, h2, h3, NodeDatum.cumPos_shape, NodeDatum.lowPos_shape]

lemma length_baseRungs (F : NodeFamily) (d : NodeDatum) (h : ℕ) :
    (baseRungs F d h).length = listLen F d h := by
  unfold baseRungs
  split_ifs <;> simp [lin, lin2]

lemma take_lin (e : ℤ) (c m : ℕ) : (lin e m).take c = lin e (min c m) := take_ariL _ _ _

lemma take_lin2 (e : ℤ) (c m : ℕ) : (lin2 e m).take c = lin2 e (min c m) := take_ariL _ _ _

lemma NodeDatum.level_shape (d : NodeDatum) : d.shape.level = d.level := by
  show d.shape.netOrder - (d.shape.J : ℤ) = d.netOrder - (d.J : ℤ)
  rw [NodeDatum.netOrder_shape]
  rfl

lemma NodeDatum.dim_shape (d : NodeDatum) : d.shape.dim = d.dim := by
  unfold NodeDatum.dim
  rw [NodeDatum.poleOrder_shape]

lemma listLen_shape (F : NodeFamily) (d : NodeDatum) (h : ℕ) :
    listLen F d.shape h = listLen F d h := by
  simp [listLen, NodeDatum.dim_shape]

lemma baseRungs_shape (F : NodeFamily) (d : NodeDatum) (h : ℕ) :
    baseRungs F d.shape h = baseRungs F d h := by
  unfold baseRungs
  rw [listLen_shape, NodeDatum.level_shape]
  have hc : (F.reflection = true ∧ d.shape.Parity ∧ F.L2Case) ↔
      (F.reflection = true ∧ d.Parity ∧ F.L2Case) :=
    and_congr Iff.rfl (and_congr (NodeDatum.parity_shape d) Iff.rfl)
  by_cases hq : F.reflection = true ∧ d.Parity ∧ F.L2Case
  · rw [if_pos (hc.2 hq), if_pos hq]
  · rw [if_neg (fun h' => hq (hc.1 h')), if_neg hq]

lemma NodeDatum.level_eq_orderList (d : NodeDatum) : d.level = d.orderList.sum - d.J := by
  simp [NodeDatum.level, NodeDatum.netOrder_eq_sum]

/-! ### Local rows -/

/-- A row of the local table (schema §3 R2): a guard on the family and the local datum (the fields of
`δ(C)` it reads) and the rung list it assigns, at test-space size `h`.  The row theorem is a theorem
about the real class matrix (`UR/LocalForm`): for every class whose `δ(C)` satisfies `guard`, the class
matrix satisfies `RungRel v (rungs F δ(C) h)`; each row module proves it. -/
structure LocalRow where
  guard : NodeFamily → NodeDatum → Prop
  rungs : NodeFamily → NodeDatum → ℕ → List ℤ

section Apply

variable {K : Type*} [Field K]

/-- **How Theorem UR applies the rows.**  Take classes `t ∈ u`, each with a row `ρ t` whose theorem gave
`RungRel v ((ρ t).rungs (F t) (d t) h) (H t)` for the class matrix `H t`.  Then the sum of the class
matrices has `v (det) ≥` the sum of any `h` smallest pooled rungs. -/
theorem LocalRow.pooled_val_ge {v : AddValuation K (WithTop ℤ)} {s : Type*} [DecidableEq s]
    (ρ : s → LocalRow) (F : s → NodeFamily) (d : s → NodeDatum) (h : ℕ)
    (H : s → Matrix (Fin h) (Fin h) K) (u : Finset s)
    (hrel : ∀ t ∈ u, RungRel v ((ρ t).rungs (F t) (d t) h) (H t))
    (S : Finset (RungIdx fun t => (ρ t).rungs (F t) (d t) h)) (hS : S.card = h)
    (hmin : ∀ T : Finset (RungIdx fun t => (ρ t).rungs (F t) (d t) h), (∀ x ∈ T, x.1 ∈ u) →
      T.card = S.card →
      ∑ x ∈ S, RungIdx.rung (fun t => (ρ t).rungs (F t) (d t) h) x ≤
        ∑ x ∈ T, RungIdx.rung (fun t => (ρ t).rungs (F t) (d t) h) x) :
    ((∑ x ∈ S, RungIdx.rung (fun t => (ρ t).rungs (F t) (d t) h) x : ℤ) : WithTop ℤ) ≤
      v (∑ t ∈ u, H t).det :=
  RungRel.pooled_det_ge _ H u hrel S (by simpa using hS) hmin

end Apply

end CatalanCore.Uniform.Content.Generic.UR
