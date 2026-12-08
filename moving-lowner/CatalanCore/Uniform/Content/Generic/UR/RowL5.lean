module

public import CatalanCore.Uniform.Content.Generic.UR.Rungs
public import CatalanCore.Uniform.Content.Generic.UR.FamilyRank

@[expose] public section

/-!
# Row L5 (row C33): dead class, `d` zeros

Schema §3 (R2), row L5 ([ADD] A.6(1)): the family has a start `A₀` and `x` lies beyond the last pole of
the class (no pole node, or `x > A₀ +` the largest pole node of the class).  The class form has `d`
rungs, all `0`, where `d = d(β) = Σ_{y ∈ C} P(y)` is the class rank (`NodeDatum.dim`).

Read from `δ(C)`: the dead flag `dead` (built in step 1 from the start and the pole segments;
`dead_datumAt_iff` below states that it is exactly the geometric condition of [ADD] A.6(1)) and the
class rank `poleOrder` of the windows.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic

/-- The guard of L5: the class is dead (a start `A₀` and every pole node `y` has `y + A₀ < x`). -/
def guardL5 (_ : NodeFamily) (d : NodeDatum) : Prop := d.dead = true

/-- Row L5: `d` zero rungs. -/
def rungsL5 (_ : NodeFamily) (d : NodeDatum) (_ : ℕ) : List ℤ := List.replicate d.dim 0

/-- Row L5 of the local table. -/
def rowL5 : LocalRow := { guard := guardL5, rungs := rungsL5 }

theorem rungsL5_length (F : NodeFamily) (d : NodeDatum) (h : ℕ) :
    (rungsL5 F d h).length = d.dim := by
  simp [rungsL5]

/-- Every rung is `0`. -/
theorem rungsL5_zero (F : NodeFamily) (d : NodeDatum) (h : ℕ) : ∀ r ∈ rungsL5 F d h, r = 0 := by
  intro r hr
  exact (List.eq_of_mem_replicate hr)

/-- **Closed count** `n(v) = d` for `v ≥ 0`, `0` below. -/
theorem rungsL5_rcnt (F : NodeFamily) (d : NodeDatum) (h : ℕ) (v : ℤ) :
    rcnt (rungsL5 F d h) v = if 0 ≤ v then d.dim else 0 :=
  rcnt_replicate_zero _ _

/-- **Closed sum** `s(v) = 0`. -/
theorem rungsL5_rsum (F : NodeFamily) (d : NodeDatum) (h : ℕ) (v : ℤ) :
    rsum (rungsL5 F d h) v = 0 :=
  rsum_replicate_zero _ _

/-- The row reads only the dead flag and the class rank, no coefficient sum. -/
theorem rungsL5_shape (F : NodeFamily) (d : NodeDatum) (h : ℕ) :
    rungsL5 F d.shape h = rungsL5 F d h := by
  simp [rungsL5, NodeDatum.dim_shape]

theorem guardL5_shape (F : NodeFamily) (d : NodeDatum) : guardL5 F d.shape ↔ guardL5 F d :=
  Iff.rfl

/-- **The dead flag of the datum is the geometric condition of [ADD] A.6(1)**: a class of the family
`F` (label `b`, modulus `x`) is dead exactly when `F` has a start `A₀` and every pole node `y` of the
class satisfies `y + A₀ < x` (equivalently `x > A₀ +` the largest pole node, or there is no pole node). -/
theorem dead_datumAt_iff (F : NodeFamily) {x : ℚ} (hx : 0 < x) (n : ℕ) (b : ℚ) :
    (F.datumAt n x b).dead = true ↔
      ∃ A0, F.start = some A0 ∧ ∀ y ∈ Cls F.reflection b x ∩ F.poleSupport, y + A0 < x := by
  classical
  show F.dead x b = true ↔ _
  unfold NodeFamily.dead
  exact decide_eq_true_iff.trans (NodeFamily.deadProp_iff_geometric F hx)


/-! ### The dead class on the class form ([F1] Prop 3.2 last clause, [ADD] Thm A.6(2))

A class whose poles all have a window `N_a < p` has integral window sums (`1 ≤ i ≤ N_a < p` are
`p`-units).  Under (RS) (all poles left of the start) it has exactly one pole point: a second pole would lie
in the window of the first (`dead_one_pole`).  Then every entry of the class Hankel matrix is integral: the
weights `wt t` are integral, the regular factor `U_a` has integral coefficients (no other pole in the class;
the other points of the class are zeros at distance `p`), and the Taylor coefficients of `X^k` at an integer
are integral.  The rank bound (`UR/ClassRank`) gives the vanishing of the minors above the class rank, so
the class has `D` zero rungs, `D = Σ_{a ∈ C} m_a ≤ d`. -/

section Dead

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- A power series with integral coefficients. -/
def IntS (v : AddValuation K (WithTop ℤ)) (f : PowerSeries K) : Prop :=
  ∀ k : ℕ, 0 ≤ v (PowerSeries.coeff k f)

lemma IntS.mul {f g : PowerSeries K} (hf : IntS v f) (hg : IntS v g) : IntS v (f * g) := by
  intro k
  rw [PowerSeries.coeff_mul]
  refine AddValuation.map_le_sum v fun x _ => ?_
  rw [AddValuation.map_mul]
  exact add_nonneg (hf _) (hg _)

lemma IntS.one : IntS v (1 : PowerSeries K) := by
  intro k
  rw [PowerSeries.coeff_one]
  by_cases hk : k = 0
  · simp [hk, AddValuation.map_one]
  · simp [hk]

lemma IntS.pow {f : PowerSeries K} (hf : IntS v f) (n : ℕ) : IntS v (f ^ n) := by
  induction n with
  | zero => simpa using (IntS.one (v := v))
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma IntS.prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries K)
    (h : ∀ i ∈ s, IntS v (f i)) : IntS v (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IntS.one (v := v))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma IntS.lin {δ : K} (hδ : 0 ≤ v δ) : IntS v (PowerSeries.X + PowerSeries.C δ) := by
  intro k
  rw [map_add, PowerSeries.coeff_X, PowerSeries.coeff_C]
  by_cases h0 : k = 0
  · subst h0; simpa using hδ
  · by_cases h1 : k = 1
    · subst h1; simp [AddValuation.map_one]
    · simp [h0, h1]

lemma IntS.ser {δ : K} (hδ : v δ = 0) : IntS v (facSer δ) := by
  intro k
  have hδ' : v δ = ((0 : ℤ) : WithTop ℤ) := by rw [hδ]; simp
  unfold facSer
  rw [PowerSeries.coeff_mk, AddValuation.map_mul, v_zpow_of hδ', AddValuation.map_pow,
    AddValuation.map_neg, AddValuation.map_one]
  simp

/-- `(u + δ)^o` is integral when `v δ ≥ 0` and either `o ≥ 0` or `δ` is a unit. -/
lemma IntS.of_facPow {δ : K} (hδ : 0 ≤ v δ) (o : ℤ) (h : 0 ≤ o ∨ v δ = 0) :
    IntS v (facPow δ o) := by
  unfold facPow
  split_ifs with ho
  · exact (IntS.lin hδ).pow _
  · rcases h with h | h
    · omega
    · exact (IntS.ser h).pow _

/-- The regular factor at the pole of a class with no other pole is integral. -/
lemma Ureg_intS {conf : Conf} {p : ℕ} {ρ : ℤ} (hB : Bulk v conf p ρ) {a : ℤ}
    (ha : a ∈ conf.cls p ρ) (hnp : ∀ b ∈ conf.cls p ρ, b ≠ a → 0 ≤ conf.ord b) :
    IntS v (conf.Ureg a) := by
  unfold Conf.Ureg
  refine IntS.prod _ _ fun b hb => ?_
  have hbpts : b ∈ conf.pts := Finset.mem_of_mem_erase hb
  by_cases hbc : b ∈ conf.cls p ρ
  · have hne := Finset.ne_of_mem_erase hb
    have h1 := hB.same a ha b hbc hne
    exact IntS.of_facPow (by rw [h1]; simp) _ (Or.inl (hnp b hbc hne))
  · have h0 := hB.other a ha b hbpts hbc
    exact IntS.of_facPow (by rw [h0]) _ (Or.inr h0)

lemma readJetU_nonneg {m : ℕ} {wt : ℕ → K} {U Γ : PowerSeries K} (hwt : ∀ t, 0 ≤ v (wt t))
    (hU : IntS v U) (hΓ : IntS v Γ) : 0 ≤ v (readJetU m wt U Γ) := by
  rw [readJetU_apply]
  refine AddValuation.map_le_sum v fun t _ => ?_
  rw [AddValuation.map_mul]
  refine add_nonneg (hwt t) ?_
  refine AddValuation.map_le_sum v fun x _ => ?_
  rw [AddValuation.map_mul]
  exact add_nonneg (hU _) (hΓ _)

/-- The weights of a local form with a window `N < p` are integral: the window sum `hrat` has `p`-unit
denominators. -/
lemma jetWeight_nonneg_dead {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K}
    (hint : ∀ n : ℤ, 0 ≤ v ((n : ℤ) : K)) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k))
    {a : ℤ} {N : ℕ} (hN : ∀ i : ℕ, 1 ≤ i → i ≤ N → v (((i : ℤ)) : K) = 0) (t : ℕ) :
    0 ≤ v (jetWeight J Ω c a N t) := by
  unfold jetWeight
  rw [AddValuation.map_mul]
  refine add_nonneg (hint _) ?_
  have h1 : 0 ≤ v (Ω a (J + 1 + t)) := by
    exact hΩ _ _
  have h2 : 0 ≤ v (hrat c a N (J + 1 + t)) := by
    unfold hrat
    refine AddValuation.map_le_sum v fun i hi => ?_
    have hi' := Finset.mem_Icc.mp hi
    rw [AddValuation.map_mul]
    refine add_nonneg (hc _) ?_
    have h0 : v (((i : ℤ)) : K) = ((0 : ℤ) : WithTop ℤ) := by rw [hN i hi'.1 hi'.2]; simp
    rw [v_zpow_of h0]
    simp
  exact le_trans (le_min h1 h2) (AddValuation.map_sub v _ _)

/-- **Integrality of a dead class form.**  Every pole of the class has a window `< p` (dead), the class has
at most one pole point, and the test germs are integral: then `ℒ_C Γ` is integral. -/
theorem classFormG_nonneg_dead {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ : ℤ}
    (hB : Bulk v conf p ρ) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k))
    (hv : PAdicVal v p)
    (hdead : ∀ a ∈ conf.cls p ρ, conf.ord a < 0 → conf.win a < p)
    (hone : ∀ a ∈ conf.cls p ρ, ∀ b ∈ conf.cls p ρ, conf.ord a < 0 → conf.ord b < 0 → a = b)
    {Γ : Germs K} (hΓ : ∀ a ∈ conf.cls p ρ, IntS v (Γ a)) :
    0 ≤ v (classFormG conf J Ω c p ρ Γ) := by
  unfold classFormG
  rw [formG_apply]
  refine AddValuation.map_le_sum v fun a ha => ?_
  unfold Conf.readJet
  by_cases hneg : conf.ord a < 0
  · refine readJetU_nonneg (fun t => jetWeight_nonneg_dead hB.int hΩ hc
      (fun i h1 h2 => by
        have := v_nat_eq_zero_of_lt hv (i := i) (by omega) (lt_of_le_of_lt h2 (hdead a ha hneg))
        simpa using this) t) ?_ (hΓ a ha)
    refine Ureg_intS hB ha (fun b hb hne => ?_)
    by_contra hlt
    exact hne (hone b hb a ha (by omega) hneg)
  · have hm : conf.poleOrd a = 0 := by unfold Conf.poleOrd; omega
    rw [hm, readJetU_apply]
    simp [AddValuation.map_zero]

/-- The Taylor coefficients of `X^k` at an integer are integral. -/
lemma jetGerm_X_pow_intS (hint : ∀ n : ℤ, 0 ≤ v ((n : ℤ) : K)) (a : ℤ) (k : ℕ) :
    IntS v (jetGerm ((a : ℤ) : K) (Polynomial.X ^ k)) := by
  intro i
  show 0 ≤ v (PowerSeries.coeff i (PowerSeries.mk fun j =>
    (Polynomial.taylor ((a : ℤ) : K) (Polynomial.X ^ k)).coeff j))
  rw [PowerSeries.coeff_mk, Polynomial.taylor_pow, Polynomial.taylor_X,
    Polynomial.coeff_X_add_C_pow, AddValuation.map_mul, AddValuation.map_pow]
  refine add_nonneg (nsmul_nonneg (hint a) _) ?_
  have := hint ((k.choose i : ℕ) : ℤ)
  simpa using this

/-- **A dead class has at most one pole point** (RS).  If all poles lie left of the start `k₀`
(`a < k₀`, window `N_a = k₀ − 1 − a`), two distinct poles `a < b` of one class differ by a positive
multiple of `p`, so `b ≤ k₀ − 1` lies in the window of `a`, which then is `≥ p`: not dead. -/
theorem dead_one_pole {conf : Conf} {p : ℕ} {ρ : ℤ} {k0 : ℤ} (hp : 0 < p)
    (hS : conf.StartOK k0)
    (hdead : ∀ a ∈ conf.cls p ρ, conf.ord a < 0 → conf.win a < p)
    {a b : ℤ} (ha : a ∈ conf.cls p ρ) (hb : b ∈ conf.cls p ρ)
    (hao : conf.ord a < 0) (hbo : conf.ord b < 0) : a = b := by
  have key : ∀ {a b : ℤ}, a ∈ conf.cls p ρ → b ∈ conf.cls p ρ → conf.ord a < 0 → conf.ord b < 0 →
      a < b → False := by
    intro a b ha hb hao hbo hab
    have ha' := Conf.mem_cls.mp ha
    have hb' := Conf.mem_cls.mp hb
    have hdvd : (p : ℤ) ∣ b - a := by
      rw [Int.dvd_iff_emod_eq_zero]
      exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp (hb'.2.trans ha'.2.symm)
    have hle : (p : ℤ) ≤ b - a := Int.le_of_dvd (by omega) hdvd
    have h2 := hS.2 b hb'.1 hbo
    have h1 : (conf.win a : ℤ) = k0 - 1 - a := by
      rw [hS.1 a]; exact Int.toNat_of_nonneg (by have := hS.2 a ha'.1 hao; omega)
    have h3 := hdead a ha hao
    omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key ha hb hao hbo h
  · exact key hb ha hbo hao h

/-- **The class Hankel matrix of a dead class is integral.** -/
theorem classHankel_dead_nonneg {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ : ℤ}
    (hB : Bulk v conf p ρ) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k))
    (hv : PAdicVal v p)
    (hdead : ∀ a ∈ conf.cls p ρ, conf.ord a < 0 → conf.win a < p)
    (hone : ∀ a ∈ conf.cls p ρ, ∀ b ∈ conf.cls p ρ, conf.ord a < 0 → conf.ord b < 0 → a = b)
    {h : ℕ} (r s : Fin h) :
    0 ≤ v (gramG (classFormG conf J Ω c p ρ) (monoFam K h) r s) := by
  show 0 ≤ v (classFormG conf J Ω c p ρ (monoFam K h r s))
  exact classFormG_nonneg_dead hB hΩ hc hv hdead hone
    (fun a _ => jetGerm_X_pow_intS hB.int a _)

/-- **The class Hankel matrix of a dead class has `m` zero rungs** for any `m ≥ min h D`
(`D = Σ_{a ∈ C} m_a` the class rank): entries integral, minors above the rank vanish. -/
theorem classHankel_dead_rel {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ : ℤ}
    (hB : Bulk v conf p ρ) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k))
    (hv : PAdicVal v p)
    (hdead : ∀ a ∈ conf.cls p ρ, conf.ord a < 0 → conf.win a < p)
    (hone : ∀ a ∈ conf.cls p ρ, ∀ b ∈ conf.cls p ρ, conf.ord a < 0 → conf.ord b < 0 → a = b)
    (h m : ℕ) (hm : min h (∑ a ∈ conf.cls p ρ, conf.poleOrd a) ≤ m) :
    MinorRel v (fun _ : Fin m => (0 : ℤ)) (gramG (classFormG conf J Ω c p ρ) (monoFam K h)) := by
  have hent : ∀ r s : Fin h, (((0 : ℤ) + 0 + 0 : ℤ) : WithTop ℤ) ≤
      v (gramG (classFormG conf J Ω c p ρ) (monoFam K h) r s) := by
    intro r s
    have h0 : (((0 : ℤ) + 0 + 0 : ℤ) : WithTop ℤ) = 0 := by simp
    rw [h0]
    exact classHankel_dead_nonneg hB hΩ hc hv hdead hone r s
  have hz : ∀ j, m < j → ∀ f g : Fin j → Fin h,
      ((gramG (classFormG conf J Ω c p ρ) (monoFam K h)).submatrix f g).det = 0 := by
    intro j hj f g
    by_cases hjh : h < j
    · exact det_zero_of_card_lt (v := v) hjh _ f g
    · exact classHankel_det_eq_zero conf J Ω c p ρ (by omega) f g
  have := MinorRel.of_entries (v := v) (m := m) (0 : ℤ) (fun _ => 0) (fun _ => 0)
    monotone_const monotone_const _ hent hz
  simpa using this

/-- The rung relation with the list of `k` zeros. -/
theorem rungRel_replicate_zero {m n : Type*} (k : ℕ) {H : Matrix m n K}
    (h : MinorRel v (fun _ : Fin k => (0 : ℤ)) H) : RungRel v (List.replicate k 0) H := by
  show MinorRel v (fun i : Fin (List.replicate k (0 : ℤ)).length => (List.replicate k (0 : ℤ)).get i) H
  exact MinorRel.of_equiv (a' := fun i : Fin (List.replicate k (0 : ℤ)).length => (List.replicate k (0 : ℤ)).get i)
    (finCongr (by simp : k = (List.replicate k (0 : ℤ)).length)) (fun i => by simp) h

end Dead

/-! ### Row L5 on the class matrix of a node family -/

section Family

/-- **The dead flag of the datum `δ(C)` is the dead property of the label `r/n`** (the datum is read at the
representative of the class, and `DeadProp` depends only on the class). -/
theorem datum_dead_iff (F : NodeFamily) (hF : F.reflection = false) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (r : ℤ) :
    (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).dead = true ↔
      F.DeadProp ((p : ℚ) / n) ((r : ℚ) / n) := by
  classical
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : (0 : ℚ) < (p : ℚ) / n := by
    have : (0 : ℚ) < p := by exact_mod_cast hp
    positivity
  set x : ℚ := (p : ℚ) / n with hxdef
  set b : ℚ := rep1 x ((r : ℚ) / n) with hb
  have hdat : F.datum n x ((r : ℚ) / n) = F.datumAt n x b := by
    simp [NodeFamily.datum, rep, hF, hb]
  have hbb : rep1 x b = rep1 x ((r : ℚ) / n) := by
    rw [hb]; exact rep1_of_mem hx (rep1_nonneg hx _) (rep1_lt hx _)
  have hcl : Cls F.reflection b x = Cls F.reflection ((r : ℚ) / n) x := by
    ext y
    rw [hF, Cls_false, Cls_false, mem_Cls1_iff hx y b, mem_Cls1_iff hx y ((r : ℚ) / n), hbb]
  rw [hdat]
  show F.dead x b = true ↔ _
  unfold NodeFamily.dead
  rw [decide_eq_true_iff, NodeFamily.deadProp_iff_geometric F hx,
    NodeFamily.deadProp_iff_geometric F hx, hcl]

/-- **Row L5 (C33), proved on the class form.**  Let `F` be a one-sided node family at scale `n`, `p` a prime
(`PAdicVal v p`) with the class `r/n` (position class `−r`) in the bulk regime, with integral constants `Ω`
and coefficients, and all poles left of the start (`PolesLeft`, so the invariant (RS) holds).  If
the class is dead (`δ(C).dead`: a start `A₀` and every pole node `y` has
`y + A₀ < x`, i.e. every window is `< p`), then the class Hankel matrix has the rung relation with the `d`
zeros `rungsL5 = 0^{d}`, `d = d(β)` the class rank: every `j × j` minor is `0` or integral (`j ≤ d`), and every
minor of size `> d` vanishes. -/
theorem ur_L5Ω {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} (F : NodeFamily)
    (hF : F.reflection = false) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (hv : PAdicVal v p) (r : ℤ)
    (Ω : ℤ → ℕ → K) (h : ℕ) (hPL : F.PolesLeft)
    (hB : Bulk v (Conf.ofFamily F n) p (-r)) (hΩ : ∀ a s, 0 ≤ v (Ω a s))
    (hc : ∀ k, 0 ≤ v (F.coefZ n K k))
    (hg : guardL5 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n))) :
    RungRel v (rungsL5 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) h) (F.classMatΩ n p r Ω h) := by
  set d := F.datum n ((p : ℚ) / n) ((r : ℚ) / n) with hd
  have hdead := (datum_dead_iff F hF hn hp r).mp hg
  obtain ⟨A0, -, hw⟩ := NodeFamily.dead_win_of_dead F hF hn hp r hdead
  have hS := Conf.ofFamily_startOK F hn hPL
  have hone : ∀ a ∈ (Conf.ofFamily F n).cls p (-r), ∀ b ∈ (Conf.ofFamily F n).cls p (-r),
      (Conf.ofFamily F n).ord a < 0 → (Conf.ofFamily F n).ord b < 0 → a = b :=
    fun a ha b hb hao hbo => dead_one_pole hp hS hw ha hb hao hbo
  have hDle : ∑ a ∈ (Conf.ofFamily F n).cls p (-r), (Conf.ofFamily F n).poleOrd a ≤ d.dim :=
    rank_le_dim F hF hn hp r
  have hmin : min h (∑ a ∈ (Conf.ofFamily F n).cls p (-r), (Conf.ofFamily F n).poleOrd a) ≤
      d.dim := by omega
  unfold rungsL5
  exact rungRel_replicate_zero d.dim
    (classHankel_dead_rel (J := F.J) hB hΩ hc hv hw hone h d.dim hmin)

/-- **Row L5 for the twist form** `Ω a s = c a · Λ s` (the unchanged `classMat` signature). -/
theorem ur_L5 {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} (F : NodeFamily)
    (hF : F.reflection = false) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (hv : PAdicVal v p) (r : ℤ)
    (Λ : ℕ → K) (h : ℕ) (hPL : F.PolesLeft)
    (hB : Bulk v (Conf.ofFamily F n) p (-r)) (hΛ : ∀ s, 0 ≤ v (Λ s))
    (hc : ∀ k, 0 ≤ v (F.coefZ n K k))
    (hg : guardL5 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n))) :
    RungRel v (rungsL5 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) h) (F.classMat n p r Λ h) :=
  ur_L5Ω F hF hn hp hv r _ h hPL hB (Omega.twist_nonneg hc hΛ) hc hg

end Family

end CatalanCore.Uniform.Content.Generic.UR
