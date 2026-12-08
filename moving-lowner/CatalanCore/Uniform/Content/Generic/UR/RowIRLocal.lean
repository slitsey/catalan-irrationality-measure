module

public import CatalanCore.Uniform.Content.Generic.HOL.DictGamma

@[expose] public section

/-! The exact scalar term route of IR3–IR4 on the Gamma dictionary's configuration. -/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

noncomputable section

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- Bulk valuation of the regular product at the pole. Each other point in
the class supplies one power of the prime, counted with its signed order. -/
def irLead (C : Conf) (p : ℕ) (a : ℤ) : ℤ :=
  ∑ b ∈ C.pts.erase a, if b ∈ C.cls p a then C.ord b else 0

/-- The Taylor loss sees the nonzero orders in the prime class. A site
whose Gamma runs cancel makes no contribution to the regular product. -/
def irPrimeCompanions (C : Conf) (p : ℕ) (a : ℤ) : Finset ℤ :=
  ((C.cls p a).erase a).filter fun b => C.ord b ≠ 0

/-- The minimum of the rational and zeta coefficient bounds at one pole. -/
def irPoleRung (C : Conf) (p J : ℕ) (a : ℤ) : ℤ :=
  irLead C p a -
    if p ≤ C.win a then (C.poleOrd a : ℤ) + J
    else if irPrimeCompanions C p a = ∅ then 0 else (C.poleOrd a : ℤ) - 1

def irCoordinate (a : ℤ) (N s : ℕ) : Option ℕ → K
  | none => -hrat (fun _ => (1 : K)) a N s
  | some j => if j = s then 1 else 0

/-- The coordinate of the IR1 partial-fraction term. The rational coordinate
is indexed by none and the formal zeta coordinates by some s. -/
def irTerm (C : Conf) (J : ℕ) (a : ℤ) (i : ℕ) (k : Option ℕ) : K :=
  let l := C.poleOrd a - i
  PowerSeries.coeff i (C.Ureg a) * (Nat.choose (l + J - 1) J : K) *
    irCoordinate a (C.win a) (l + J) k

private theorem ir_order_zero_of_no_companion {C : Conf} {p : ℕ} {a b : ℤ}
    (hd : irPrimeCompanions C p a = ∅) (hba : b ≠ a) (hb : b ∈ C.cls p a) :
    C.ord b = 0 := by
  by_contra hz
  have h : b ∈ irPrimeCompanions C p a :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨hba, hb⟩, hz⟩
  simp [hd] at h

private theorem ir_point_regular_integral {C : Conf} {p : ℕ} {a : ℤ}
    (bulk : Bulk v C p a) (ha : a ∈ C.cls p a)
    (hd : irPrimeCompanions C p a = ∅) (i : ℕ) :
    0 ≤ v (PowerSeries.coeff i (C.Ureg a)) := by
  have hmul : ∀ (f g : PowerSeries K), (∀ j, 0 ≤ v (PowerSeries.coeff j f)) →
      (∀ j, 0 ≤ v (PowerSeries.coeff j g)) → ∀ j, 0 ≤ v (PowerSeries.coeff j (f * g)) := by
    intro f g hf hg j
    rw [PowerSeries.coeff_mul]
    exact AddValuation.map_le_sum v fun x _ => by
      rw [AddValuation.map_mul]
      exact add_nonneg (hf x.1) (hg x.2)
  have hone : ∀ j : ℕ, 0 ≤ v (PowerSeries.coeff j (1 : PowerSeries K)) := by
    intro j
    by_cases hj : j = 0 <;> simp [PowerSeries.coeff_one, hj, AddValuation.map_one]
  have hpow : ∀ (f : PowerSeries K), (∀ j, 0 ≤ v (PowerSeries.coeff j f)) →
      ∀ m j : ℕ, 0 ≤ v (PowerSeries.coeff j (f ^ m)) := by
    intro f hf m
    induction m with
    | zero => simpa using hone
    | succ m ih => rw [pow_succ]; exact hmul _ _ ih hf
  unfold Conf.Ureg
  set sites := C.pts.erase a
  have hunits : ∀ b ∈ sites, C.ord b = 0 ∨ v (((a - b : ℤ)) : K) = 0 := by
    intro b hb
    by_cases hbc : b ∈ C.cls p a
    · exact Or.inl (ir_order_zero_of_no_companion hd (ne_of_mem_erase hb) hbc)
    · exact Or.inr (bulk.other a ha b (mem_of_mem_erase hb) hbc)
  clear_value sites
  induction sites using Finset.induction_on generalizing i with
  | empty => simpa using hone i
  | insert b sites hb ih =>
    rw [prod_insert hb]
    refine hmul _ _ ?_ (fun j => ?_) i
    · rcases hunits b (mem_insert_self _ _) with hz | hunit
      · simpa [facPow, hz] using hone
      · unfold facPow
        split_ifs
        · refine hpow _ (fun j => ?_) _
          rw [map_add, PowerSeries.coeff_X, PowerSeries.coeff_C]
          by_cases h0 : j = 0
          · subst j; simpa using bulk.int (a - b)
          · by_cases h1 : j = 1 <;> simp [h0, h1, AddValuation.map_one]
        · refine hpow _ (fun j => ?_) _
          rw [facSer, PowerSeries.coeff_mk, AddValuation.map_mul, AddValuation.map_pow,
            AddValuation.map_neg, AddValuation.map_one,
            v_zpow_of (show v (((a - b : ℤ)) : K) = ((0 : ℤ) : WithTop ℤ) by simpa using hunit)]
          simp
    · exact ih j (fun c hc => hunits c (mem_insert_of_mem hc))

private theorem ir_harmonic_val {C : Conf} {p : ℕ} {a : ℤ}
    (bulk : Bulk v C p a) (ha : a ∈ C.cls p a) (hpv : PAdicVal v p) (s : ℕ) :
    ((if p ≤ C.win a then -(s : ℤ) else 0 : ℤ) : WithTop ℤ) ≤
      v (hrat (fun _ => (1 : K)) a (C.win a) s) := by
  split_ifs with h
  · exact hrat_ge (fun _ => by simp [AddValuation.map_one]) (bulk.win_ub a ha) bulk.int s
  · unfold hrat
    refine AddValuation.map_le_sum v fun i hi => ?_
    rw [one_mul]
    have hi' := mem_Icc.mp hi
    have hu : v (((i : ℤ)) : K) = ((0 : ℤ) : WithTop ℤ) := by
      rw [Int.cast_natCast, hpv.nat i (by omega),
        multiplicity_eq_zero_of_not_dvd (fun hd => h (le_trans (Nat.le_of_dvd (by omega) hd) hi'.2))]
      rfl
    rw [v_zpow_of hu]
    simp

private theorem ir_term_valuation {C : Conf} {p J : ℕ} {a : ℤ}
    (bulk : Bulk v C p a) (ha : a ∈ C.cls p a) (hpv : PAdicVal v p)
    {i : ℕ} (hi : i < C.poleOrd a) (k : Option ℕ) :
    (irPoleRung C p J a : WithTop ℤ) ≤ v (irTerm C J a i k) := by
  set l := C.poleOrd a - i with hl
  have hs : (l : ℤ) = (C.poleOrd a : ℤ) - i := by omega
  have hcoeff : ((irLead C p a - if irPrimeCompanions C p a = ∅ then 0 else (i : ℤ) : ℤ) :
      WithTop ℤ) ≤ v (PowerSeries.coeff i (C.Ureg a)) := by
    split_ifs with hd
    · have hz : irLead C p a = 0 := by
        unfold irLead
        refine sum_eq_zero fun b hb => ?_
        by_cases hbc : b ∈ C.cls p a
        · simp [hbc, ir_order_zero_of_no_companion hd (ne_of_mem_erase hb) hbc]
        · simp [hbc]
      simpa [hz] using ir_point_regular_integral bulk ha hd i
    · exact Ureg_bd bulk ha i
  have hchoose : 0 ≤ v ((Nat.choose (l + J - 1) J : ℕ) : K) := by
    simpa using bulk.int (Nat.choose (l + J - 1) J)
  have hcoord : ((if p ≤ C.win a then -(↑(l + J) : ℤ) else 0 : ℤ) : WithTop ℤ) ≤
      v (irCoordinate a (C.win a) (l + J) k) := by
    cases k with
    | none => rw [irCoordinate, AddValuation.map_neg]; exact ir_harmonic_val bulk ha hpv (l + J)
    | some s =>
      have hzero : (0 : WithTop ℤ) ≤ v (if s = l + J then (1 : K) else 0) := by
        split_ifs <;> simp [AddValuation.map_one]
      change _ ≤ v (if s = l + J then (1 : K) else 0)
      refine le_trans ?_ hzero
      have hs0 : 0 ≤ (↑(l + J) : ℤ) := Int.natCast_nonneg _
      split_ifs <;> exact WithTop.coe_le_coe.mpr (by omega)
  change _ ≤ v (PowerSeries.coeff i (C.Ureg a) * (Nat.choose (l + J - 1) J : K) *
    irCoordinate a (C.win a) (l + J) k)
  rw [AddValuation.map_mul, AddValuation.map_mul]
  refine le_trans ?_ (add_le_add (add_le_add hcoeff hchoose) hcoord)
  conv_rhs => rw [← WithTop.coe_zero, ← WithTop.coe_add, ← WithTop.coe_add]
  apply WithTop.coe_le_coe.mpr
  unfold irPoleRung
  split_ifs <;> omega

/-- IR3–IR4 at one exact pole, in any rational or zeta coordinate. -/
theorem ir_pole_valuation {C : Conf} {p J : ℕ} {a : ℤ}
    (bulk : Bulk v C p a) (ha : a ∈ C.pts) (hpv : PAdicVal v p) (k : Option ℕ) :
    (irPoleRung C p J a : WithTop ℤ) ≤ v (∑ i ∈ range (C.poleOrd a), irTerm C J a i k) :=
  AddValuation.map_le_sum v fun i hi =>
    ir_term_valuation bulk (Conf.mem_cls.mpr ⟨ha, rfl⟩) hpv (mem_range.mp hi) k

end

end CatalanCore.Uniform.Content.Generic.UR
