module

public import CatalanCore.Uniform.Content.Generic.UR.RowL2Cong
public import CatalanCore.Uniform.Content.Generic.UR.FamilyFormRefl
public import CatalanCore.Uniform.Content.Generic.UR.ClassRank
public import CatalanCore.Uniform.Content.Generic.UR.Rungs

@[expose] public section

/-!
# Row L2, part 2: the doubled rungs of a mirror-symmetric class ([ADD] Prop A.1, [MP] M.1)

Setting (the lattice form of [ADD] Prop A.1).  `conf` is the weight of a reflected family: points and orders
symmetric under `b ↦ −b`.  The y-class of `ρ` is the union of the x-classes `ρ` and `−ρ`; its form on even
test polynomials is `ℒ_ρ + ℒ_{−ρ}`.  `MirrorData` is the symmetry of the x-class `ρ` about `M/2`
(`M = 2ρ` for an odd number of nodes up to every threshold, `M = 2ρ − p` for an even number): the points
and orders of the class are invariant under `a ↦ M − a`, and the windows `N_a = k₀ − 1 − a` of the mirror
points agree with those of `−a` up to `⌊N/p⌋` (the leading part of the harmonic sums).

The proof (all steps exact in `K`, no `O(1)` approximation):

1. `readJet_pair`: for an even germ family (`Γ (−a) = Γ(a)(−u)`) the two local forms at `a` and `−a` are
   one form at `a` with the combined weight `pairWt` (R odd: `Ureg (−a) = ± Ureg a (−u)`, `Ureg_neg`).
2. `Ureg_mirror`: `U_{M−a} ≡ ε U_a(−u)` on leading parts (`BdC`): in-class factors mirror exactly,
   out-of-class factors are congruent units.
3. The test germs `(x² − β)^W` mirror to `(−1)^W (x² − β)^W` on leading parts (`β = ρ² − ρp` or `ρ²`).
4. `pair_bound`: if the weights satisfy `w' ε (−1)^k + w ≡ 0` (`weight_cong`, with the harmonic sums
   agreeing on leading parts, `Hh_cong`) then `ℒ_a + ℒ_{M−a}` gains one on even total degree `W`.
5. Summing over the class, `2 · (ℒ_ρ + ℒ_{−ρ}) (·) = Σ (pair terms)`, and `v 2 = 0`.
6. The entry bound `v ≥ e + W + [W even]`, then `MinorRel.of_entries` with the weights `2⌊i/2⌋ + 1` and
   `2⌊i/2⌋`, and the change of basis to the monomials in `y = x²`.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset
open scoped Matrix

noncomputable section

section Core

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-! ### The mirror data of a class -/

/-- The symmetry of the weight and of the class `ρ` about `M/2`. -/
structure MirrorData (conf : Conf) (p : ℕ) (ρ M : ℤ) : Prop where
  symP : ∀ b : ℤ, b ∈ conf.pts → -b ∈ conf.pts
  symO : ∀ b : ℤ, conf.ord (-b) = conf.ord b
  mirP : ∀ a ∈ conf.cls p ρ, M - a ∈ conf.cls p ρ
  mirO : ∀ a ∈ conf.cls p ρ, conf.ord (M - a) = conf.ord a
  win1 : ∀ a ∈ conf.cls p ρ, conf.win (M - a) / p = conf.win (-a) / p
  win2 : ∀ a ∈ conf.cls p ρ, conf.win (-(M - a)) / p = conf.win a / p

/-- The mirror map: `b ↦ M − b` on the class, the identity elsewhere. -/
def mirrorMap (conf : Conf) (p : ℕ) (ρ M : ℤ) (b : ℤ) : ℤ :=
  if b ∈ conf.cls p ρ then M - b else b

lemma mirrorMap_invol {conf : Conf} {p : ℕ} {ρ M : ℤ} (hM : MirrorData conf p ρ M) (b : ℤ) :
    mirrorMap conf p ρ M (mirrorMap conf p ρ M b) = b := by
  unfold mirrorMap
  by_cases hbc : b ∈ conf.cls p ρ
  · have h1 : M - b ∈ conf.cls p ρ := hM.mirP b hbc
    simp [hbc, h1]
  · simp [hbc]

lemma mirrorMap_ord {conf : Conf} {p : ℕ} {ρ M : ℤ} (hM : MirrorData conf p ρ M) (b : ℤ) :
    conf.ord (mirrorMap conf p ρ M b) = conf.ord b := by
  unfold mirrorMap
  by_cases hbc : b ∈ conf.cls p ρ
  · simp [hbc, hM.mirO b hbc]
  · simp [hbc]

lemma emod_neg_iff_int (p a b : ℤ) : a % p = b % p ↔ (-a) % p = (-b) % p := by
  constructor
  · intro h
    exact Int.ModEq.neg h
  · intro h
    have := Int.ModEq.neg h
    rw [neg_neg, neg_neg] at this
    exact this

lemma mem_cls_neg {conf : Conf} {p : ℕ} {ρ M : ℤ} (hM : MirrorData conf p ρ M) {b : ℤ} :
    b ∈ conf.cls p (-ρ) ↔ -b ∈ conf.cls p ρ := by
  rw [Conf.mem_cls, Conf.mem_cls]
  constructor
  · rintro ⟨hp, hm⟩
    refine ⟨hM.symP b hp, ?_⟩
    have := (emod_neg_iff_int (p : ℤ) b (-ρ)).mp hm
    rwa [neg_neg] at this
  · rintro ⟨hp, hm⟩
    refine ⟨by simpa using hM.symP (-b) hp, ?_⟩
    have := (emod_neg_iff_int (p : ℤ) (-b) ρ).mp hm
    rwa [neg_neg] at this

lemma sum_cls_neg {conf : Conf} {p : ℕ} {ρ M : ℤ} (hM : MirrorData conf p ρ M) {α : Type*}
    [AddCommMonoid α] (f : ℤ → α) :
    ∑ b ∈ conf.cls p (-ρ), f b = ∑ a ∈ conf.cls p ρ, f (-a) := by
  refine Finset.sum_nbij' (fun b => -b) (fun a => -a) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    exact (mem_cls_neg hM).mp hb
  · intro a ha
    exact (mem_cls_neg hM).mpr (by simpa using ha)
  · intro b _
    simp
  · intro a _
    simp
  · intro b _
    simp

lemma netC_neg_eq {conf : Conf} {p : ℕ} {ρ M : ℤ} (hM : MirrorData conf p ρ M) :
    conf.netC p (-ρ) = conf.netC p ρ := by
  unfold Conf.netC
  rw [sum_cls_neg hM]
  exact Finset.sum_congr rfl fun a _ => hM.symO a

/-! ### The weight at the mirror point -/

lemma Ureg_neg {conf : Conf} (hP : ∀ b : ℤ, b ∈ conf.pts → -b ∈ conf.pts)
    (hO : ∀ b : ℤ, conf.ord (-b) = conf.ord b) (a : ℤ) :
    (conf.Ureg (-a) : PowerSeries K) =
      PowerSeries.C (sg (∑ b ∈ conf.pts.erase a, conf.ord b) : K) * negSubHom (conf.Ureg a) := by
  unfold Conf.Ureg
  have key : ∏ b ∈ conf.pts.erase (-a), facPow (((-a - b : ℤ)) : K) (conf.ord b) =
      ∏ b ∈ conf.pts.erase a, (PowerSeries.C (sg (conf.ord b) : K) *
        negSubHom (facPow (((a - b : ℤ)) : K) (conf.ord b))) := by
    refine Finset.prod_nbij' (fun b => -b) (fun b => -b) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_erase] at hb ⊢
      exact ⟨fun h => hb.1 (by omega), hP b hb.2⟩
    · intro b hb
      rw [Finset.mem_erase] at hb ⊢
      refine ⟨fun h => hb.1 (by omega), ?_⟩
      exact hP b hb.2
    · intro b _
      simp
    · intro b _
      simp
    · intro b _
      show _ = PowerSeries.C (sg (conf.ord (-b)) : K) *
        negSubHom (facPow (((a - -b : ℤ)) : K) (conf.ord (-b)))
      have e : (((-a - b : ℤ)) : K) = -(((a - -b : ℤ)) : K) := by push_cast; ring
      rw [hO b, e, facPow_neg]
  rw [key, Finset.prod_mul_distrib]
  have h1 : ∏ b ∈ conf.pts.erase a, PowerSeries.C (sg (conf.ord b) : K) =
      PowerSeries.C (sg (∑ b ∈ conf.pts.erase a, conf.ord b) : K) := by
    rw [sg_sum, map_prod]
  have h2 : ∏ b ∈ conf.pts.erase a, negSubHom (facPow (((a - b : ℤ)) : K) (conf.ord b)) =
      negSubHom (∏ b ∈ conf.pts.erase a, facPow (((a - b : ℤ)) : K) (conf.ord b)) :=
    (map_prod negSubHom _ _).symm
  rw [h1, h2]

/-- **The regular factor at the mirror point, on leading parts**: `U_{M−a} ≡ ε · U_a(−u)` modulo `Bd (N + 1)`,
`ε = (−1)^{N}`, `N` the net order of the other points of the class.  The in-class factors mirror exactly
(`(u − δ)^o = (−1)^o (−u + δ)^o`), the out-of-class factors are units congruent mod `p`. -/
theorem Ureg_mirror {conf : Conf} {p : ℕ} {ρ M : ℤ} (hB : Bulk v conf p ρ)
    (hM : MirrorData conf p ρ M) {a : ℤ} (ha : a ∈ conf.cls p ρ) :
    BdC v (∑ b ∈ conf.pts.erase (M - a), (if b ∈ conf.cls p ρ then conf.ord b else 0))
      (conf.Ureg (M - a))
      (PowerSeries.C (sg (∑ b ∈ conf.pts.erase (M - a),
        (if b ∈ conf.cls p ρ then conf.ord b else 0)) : K) * negSubHom (conf.Ureg a)) := by
  classical
  have ha' : M - a ∈ conf.cls p ρ := hM.mirP a ha
  have hmod : (M - a) % (p : ℤ) = a % (p : ℤ) := by
    rw [(Conf.mem_cls.mp ha').2, (Conf.mem_cls.mp ha).2]
  have hbd : BdC v (∑ b ∈ conf.pts.erase (M - a), (if b ∈ conf.cls p ρ then conf.ord b else 0))
      (∏ b ∈ conf.pts.erase (M - a), facPow (((M - a - b : ℤ)) : K) (conf.ord b))
      (∏ b ∈ conf.pts.erase (M - a),
        (PowerSeries.C (sg (if b ∈ conf.cls p ρ then conf.ord b else 0) : K) *
          negSubHom (facPow (((a - mirrorMap conf p ρ M b : ℤ)) : K) (conf.ord b)))) := by
    refine BdC.prod _ (fun b => facPow (((M - a - b : ℤ)) : K) (conf.ord b))
      (fun b => PowerSeries.C (sg (if b ∈ conf.cls p ρ then conf.ord b else 0) : K) *
          negSubHom (facPow (((a - mirrorMap conf p ρ M b : ℤ)) : K) (conf.ord b)))
      (fun b => if b ∈ conf.cls p ρ then conf.ord b else 0) ?_ ?_ ?_
    · intro b hb
      have hbpts := Finset.mem_of_mem_erase hb
      have hne := Finset.ne_of_mem_erase hb
      by_cases hbc : b ∈ conf.cls p ρ
      · rw [if_pos hbc]
        exact bd_facPow_one (hB.same (M - a) ha' b hbc hne) _
      · rw [if_neg hbc]
        exact bd_facPow_zero (hB.other (M - a) ha' b hbpts hbc) _
    · intro b hb
      have hbpts := Finset.mem_of_mem_erase hb
      have hne := Finset.ne_of_mem_erase hb
      by_cases hbc : b ∈ conf.cls p ρ
      · have h1 : M - b ∈ conf.cls p ρ := hM.mirP b hbc
        have h2 : M - b ≠ a := fun h => hne (by omega)
        have hv := hB.same a ha (M - b) h1 h2
        have hmm : mirrorMap conf p ρ M b = M - b := by simp [mirrorMap, hbc]
        rw [if_pos hbc, hmm]
        exact (bd_facPow_one hv _).negSub.const_mul (v_sg _)
      · have hmm : mirrorMap conf p ρ M b = b := by simp [mirrorMap, hbc]
        rw [if_neg hbc, hmm]
        exact (bd_facPow_zero (hB.other a ha b hbpts hbc) _).negSub.const_mul (v_sg _)
    · intro b hb
      have hbpts := Finset.mem_of_mem_erase hb
      have hne := Finset.ne_of_mem_erase hb
      by_cases hbc : b ∈ conf.cls p ρ
      · have hmm : mirrorMap conf p ρ M b = M - b := by simp [mirrorMap, hbc]
        rw [if_pos hbc, hmm]
        have e : (((M - a - b : ℤ)) : K) = -(((a - (M - b) : ℤ)) : K) := by push_cast; ring
        rw [e, facPow_neg]
        exact BdC.refl _ _
      · have hmm : mirrorMap conf p ρ M b = b := by simp [mirrorMap, hbc]
        rw [if_neg hbc, hmm, sg_zero, map_one, one_mul]
        have hδ := hB.other (M - a) ha' b hbpts hbc
        have hδ' := hB.other a ha b hbpts hbc
        have hdiff : (1 : WithTop ℤ) ≤ v ((((M - a - b : ℤ)) : K) - (((a - b : ℤ)) : K)) := by
          have e : ((((M - a - b : ℤ)) : K) - (((a - b : ℤ)) : K)) = (((M - a - a : ℤ)) : K) := by
            push_cast; ring
          rw [e]
          exact hB.dvd (M - a) a hmod
        have h1 := bdC_of_intC (intC_facPow hδ hδ' hdiff (conf.ord b))
        have h2 := (bdC_negSub_self
          (fun k => intC_coeff_nonneg_facPow hδ' (conf.ord b) k)).symm
        exact h1.trans h2
  have hprod : ∏ b ∈ conf.pts.erase (M - a),
      (PowerSeries.C (sg (if b ∈ conf.cls p ρ then conf.ord b else 0) : K) *
        negSubHom (facPow (((a - mirrorMap conf p ρ M b : ℤ)) : K) (conf.ord b))) =
      PowerSeries.C (sg (∑ b ∈ conf.pts.erase (M - a),
        (if b ∈ conf.cls p ρ then conf.ord b else 0)) : K) * negSubHom (conf.Ureg a) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [sg_sum, map_prod]
    · rw [← map_prod]
      congr 1
      unfold Conf.Ureg
      refine Finset.prod_nbij' (mirrorMap conf p ρ M) (mirrorMap conf p ρ M) ?_ ?_ ?_ ?_ ?_
      · intro b hb
        rw [Finset.mem_erase] at hb ⊢
        obtain ⟨hne, hbp⟩ := hb
        by_cases hbc : b ∈ conf.cls p ρ
        · have h1 : M - b ∈ conf.cls p ρ := hM.mirP b hbc
          have hmm : mirrorMap conf p ρ M b = M - b := by simp [mirrorMap, hbc]
          rw [hmm]
          exact ⟨fun h => hne (by omega), (Conf.mem_cls.mp h1).1⟩
        · have hmm : mirrorMap conf p ρ M b = b := by simp [mirrorMap, hbc]
          rw [hmm]
          exact ⟨fun h => hbc (by rw [h]; exact ha), hbp⟩
      · intro b hb
        rw [Finset.mem_erase] at hb ⊢
        obtain ⟨hne, hbp⟩ := hb
        by_cases hbc : b ∈ conf.cls p ρ
        · have h1 : M - b ∈ conf.cls p ρ := hM.mirP b hbc
          have hmm : mirrorMap conf p ρ M b = M - b := by simp [mirrorMap, hbc]
          rw [hmm]
          exact ⟨fun h => hne (by omega), (Conf.mem_cls.mp h1).1⟩
        · have hmm : mirrorMap conf p ρ M b = b := by simp [mirrorMap, hbc]
          rw [hmm]
          exact ⟨fun h => hbc (by rw [h]; exact ha'), hbp⟩
      · intro b _
        exact mirrorMap_invol hM b
      · intro b _
        exact mirrorMap_invol hM b
      · intro b _
        rw [mirrorMap_ord hM b]
  rw [hprod] at hbd
  exact hbd

/-! ### The combined local form at `a` and `−a` -/

/-- The combined weight at `a`: the weight at `a` plus the signed weight at the mirror point `−a`. -/
def pairWt (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (a : ℤ) (t : ℕ) : K :=
  jetWeight J Ω c a (conf.win a) t +
    (sg (∑ b ∈ conf.pts.erase a, conf.ord b) : K) * (-1 : K) ^ (conf.poleOrd a - 1 - t) *
      jetWeight J Ω c (-a) (conf.win (-a)) t

/-- The combined local form at `a` (reading the germ at `a` only). -/
def pairLoc (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (a : ℤ) (G : PowerSeries K) : K :=
  readJetU (conf.poleOrd a) (pairWt conf J Ω c a) (conf.Ureg a) G

lemma readJet_pair {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K}
    (hP : ∀ b : ℤ, b ∈ conf.pts → -b ∈ conf.pts) (hO : ∀ b : ℤ, conf.ord (-b) = conf.ord b)
    (a : ℤ) (Γ : Germs K) (hΓ : Γ (-a) = negSubHom (Γ a)) :
    conf.readJet J Ω c a (Γ a) + conf.readJet J Ω c (-a) (Γ (-a)) = pairLoc conf J Ω c a (Γ a) := by
  have hm : conf.poleOrd (-a) = conf.poleOrd a := by unfold Conf.poleOrd; rw [hO]
  unfold pairLoc Conf.readJet
  rw [hm, readJetU_eq, readJetU_eq, readJetU_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Ureg_neg hP hO a, hΓ]
  have e : negSubHom (Γ a) * (PowerSeries.C (sg (∑ b ∈ conf.pts.erase a, conf.ord b) : K) *
      negSubHom (conf.Ureg a)) =
      PowerSeries.C (sg (∑ b ∈ conf.pts.erase a, conf.ord b) : K) *
        negSubHom (Γ a * conf.Ureg a) := by
    rw [map_mul]; ring
  rw [e, PowerSeries.coeff_C_mul, coeff_negSubHom]
  unfold pairWt
  ring

lemma pairWt_ge {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ : ℤ}
    (hB : Bulk v conf p ρ) (hB' : Bulk v conf p (-ρ)) (hΩ : ∀ a s, 0 ≤ v (Ω a s))
    (hc : ∀ k, 0 ≤ v (c k)) {a : ℤ} (ha : a ∈ conf.cls p ρ) (hna : -a ∈ conf.cls p (-ρ)) (t : ℕ) :
    ((-((J : ℤ) + 1 + t) : ℤ) : WithTop ℤ) ≤ v (pairWt conf J Ω c a t) := by
  unfold pairWt
  refine le_trans (le_min ?_ ?_) (AddValuation.map_add v _ _)
  · exact jetWeight_ge hB.int hΩ hc (hB.win_ub a ha) t
  · rw [AddValuation.map_mul, AddValuation.map_mul, v_sg, v_negone_pow, zero_add, zero_add]
    exact jetWeight_ge hB'.int hΩ hc (hB'.win_ub (-a) hna) t

/-! ### The abstract pair estimate -/

lemma pair_bound {m : ℕ} {S S' : PowerSeries K} {w w' : ℕ → K} {A B : ℤ} {ε : K}
    (hS : Bd v A S) (hc : Bd v (A + 1) (S' - PowerSeries.C ε * negSubHom S))
    (hw' : ∀ t < m, ((-(B + (t : ℤ)) : ℤ) : WithTop ℤ) ≤ v (w' t))
    (hww : ∀ t < m, ((-(B + (t : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤
      v (w' t * (ε * (-1 : K) ^ (m - 1 - t)) + w t)) :
    ((A - (m : ℤ) + 2 - B : ℤ) : WithTop ℤ) ≤
      v (∑ t ∈ Finset.range m, w t * PowerSeries.coeff (m - 1 - t) S +
        ∑ t ∈ Finset.range m, w' t * PowerSeries.coeff (m - 1 - t) S') := by
  rw [← Finset.sum_add_distrib]
  refine AddValuation.map_le_sum v fun t ht => ?_
  have ht' := Finset.mem_range.mp ht
  have hkz : ((m - 1 - t : ℕ) : ℤ) = (m : ℤ) - 1 - t := by omega
  have e : w t * PowerSeries.coeff (m - 1 - t) S + w' t * PowerSeries.coeff (m - 1 - t) S' =
      (w' t * (ε * (-1 : K) ^ (m - 1 - t)) + w t) * PowerSeries.coeff (m - 1 - t) S +
        w' t * PowerSeries.coeff (m - 1 - t) (S' - PowerSeries.C ε * negSubHom S) := by
    rw [map_sub, PowerSeries.coeff_C_mul, coeff_negSubHom]
    ring
  rw [e]
  refine le_trans (le_min ?_ ?_) (AddValuation.map_add v _ _)
  · rw [AddValuation.map_mul]
    have h1 := hww t ht'
    have h2 := hS (m - 1 - t)
    refine le_trans ?_ (add_le_add h1 h2)
    rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (by omega)
  · rw [AddValuation.map_mul]
    have h1 := hw' t ht'
    have h2 := hc (m - 1 - t)
    refine le_trans ?_ (add_le_add h1 h2)
    rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (by omega)

lemma v_add_ge {x y : K} {e : WithTop ℤ} (hx : e ≤ v x) (hy : e ≤ v y) : e ≤ v (x + y) :=
  le_trans (le_min hx hy) (AddValuation.map_add v _ _)

/-- **The weight identity**: with `X1' ≡ X2`, `X2' ≡ X1` on leading parts and `ε = −σ`, the combination
`w' · ε · s_k + w` of the weights at the mirror points has no leading part. -/
lemma weight_cong {f ε σ sk Oa Oa' Om Om' X1 X2 X1' X2' : K} {e : WithTop ℤ}
    (hf : (0 : WithTop ℤ) ≤ v f) (hε : v ε = 0) (hσ : v σ = 0) (hsk : v sk = 0)
    (hOa : (0 : WithTop ℤ) ≤ v Oa) (hOa' : (0 : WithTop ℤ) ≤ v Oa')
    (hOm : (0 : WithTop ℤ) ≤ v Om) (hOm' : (0 : WithTop ℤ) ≤ v Om')
    (he : e ≤ 0) (hεσ : ε = -σ) (hσσ : σ * σ = 1) (hss : sk * sk = 1)
    (hd1 : e ≤ v (X1' - X2)) (hd2 : e ≤ v (X2' - X1)) :
    e ≤ v ((f * (Oa' - X1') + σ * sk * (f * (Om' - X2'))) * (ε * sk) +
      (f * (Oa - X1) + σ * sk * (f * (Om - X2)))) := by
  subst hεσ
  have key : (f * (Oa' - X1') + σ * sk * (f * (Om' - X2'))) * (-σ * sk) +
      (f * (Oa - X1) + σ * sk * (f * (Om - X2))) =
      f * ((-σ * sk) * (Oa' - (X1' - X2)) + (-σ * σ * sk * sk) * (Om' - (X2' - X1)) + Oa +
        σ * sk * Om) := by
    linear_combination (f * X1 * (σ * σ)) * hss + (f * X1) * hσσ
  rw [key, AddValuation.map_mul]
  have hu1 : v (-σ * sk) = 0 := by
    rw [AddValuation.map_mul, AddValuation.map_neg, hσ, hsk]; simp
  have hu2 : v (-σ * σ * sk * sk) = 0 := by
    simp [AddValuation.map_mul, AddValuation.map_neg, hσ, hsk]
  have hu3 : v (σ * sk) = 0 := by
    rw [AddValuation.map_mul, hσ, hsk]; simp
  have t1 : e ≤ v ((-σ * sk) * (Oa' - (X1' - X2))) := by
    rw [AddValuation.map_mul, hu1, zero_add]
    exact le_trans (le_min (le_trans he hOa') hd1) (AddValuation.map_sub v _ _)
  have t2 : e ≤ v ((-σ * σ * sk * sk) * (Om' - (X2' - X1))) := by
    rw [AddValuation.map_mul, hu2, zero_add]
    exact le_trans (le_min (le_trans he hOm') hd2) (AddValuation.map_sub v _ _)
  have t3 : e ≤ v Oa := le_trans he hOa
  have t4 : e ≤ v (σ * sk * Om) := by
    rw [AddValuation.map_mul, hu3, zero_add]
    exact le_trans he hOm
  have t12 := v_add_ge t1 t2
  have t123 := v_add_ge t12 t3
  have t1234 := v_add_ge t123 t4
  calc e = 0 + e := by simp
    _ ≤ v f + v (((-σ * sk) * (Oa' - (X1' - X2)) + (-σ * σ * sk * sk) * (Om' - (X2' - X1)) + Oa +
        σ * sk * Om)) := add_le_add hf t1234

/-! ### Quadratic germs -/

lemma bd_quad {A : ℤ} {c0 c1 c2 : K} (h0 : ((A : ℤ) : WithTop ℤ) ≤ v c0)
    (h1 : ((A - 1 : ℤ) : WithTop ℤ) ≤ v c1) (h2 : ((A - 2 : ℤ) : WithTop ℤ) ≤ v c2) :
    Bd v A (PowerSeries.C c0 + PowerSeries.C c1 * PowerSeries.X +
      PowerSeries.C c2 * PowerSeries.X ^ 2) := by
  intro k
  rw [map_add (PowerSeries.coeff k), map_add (PowerSeries.coeff k), PowerSeries.coeff_C,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  by_cases k0 : k = 0
  · subst k0
    simpa using h0
  by_cases k1 : k = 1
  · subst k1
    simpa using h1
  by_cases k2 : k = 2
  · subst k2
    simpa using h2
  · simp [k0, k1, k2, AddValuation.map_zero]

/-- The germ at `x` of `X² − β`. -/
def sqG (β x : K) : PowerSeries K := jetGerm x (Polynomial.X ^ 2 - Polynomial.C β)

lemma sqG_eq (β x : K) : sqG β x =
    PowerSeries.X ^ 2 + PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.C (x ^ 2 - β) := by
  have htay : Polynomial.taylor x (Polynomial.X ^ 2 - Polynomial.C β) =
      Polynomial.X ^ 2 + Polynomial.C (2 * x) * Polynomial.X + Polynomial.C (x ^ 2 - β) := by
    rw [Polynomial.taylor_apply]
    simp only [Polynomial.sub_comp, Polynomial.X_pow_comp, Polynomial.C_comp, map_sub, map_mul,
      map_pow, map_ofNat]
    ring
  have h2 : sqG β x = ((Polynomial.X ^ 2 + Polynomial.C (2 * x) * Polynomial.X +
      Polynomial.C (x ^ 2 - β) : Polynomial K) : PowerSeries K) := by
    ext k
    rw [Polynomial.coeff_coe]
    show PowerSeries.coeff k (PowerSeries.mk fun i =>
      (Polynomial.taylor x (Polynomial.X ^ 2 - Polynomial.C β)).coeff i) = _
    rw [PowerSeries.coeff_mk, htay]
  rw [h2]
  simp

lemma sqG_neg (β x : K) : sqG β (-x) = negSubHom (sqG β x) := by
  rw [sqG_eq, sqG_eq]
  simp only [map_add, map_mul, map_pow, negSubHom_X, negSubHom_C, mul_neg, map_neg, neg_sq,
    map_ofNat] <;> ring

lemma polyGerm_sq_pow (β : K) (W : ℕ) (a : ℤ) :
    polyGerms ((Polynomial.X ^ 2 - Polynomial.C β) ^ W) a = (sqG β (a : K)) ^ W := by
  simp only [polyGerms, LinearMap.pi_apply]
  exact jetGerm_pow _ _ _

lemma polyGerm_sq_neg (β : K) (W : ℕ) (a : ℤ) :
    polyGerms ((Polynomial.X ^ 2 - Polynomial.C β) ^ W) (-a) =
      negSubHom (polyGerms ((Polynomial.X ^ 2 - Polynomial.C β) ^ W) a) := by
  rw [polyGerm_sq_pow, polyGerm_sq_pow, Int.cast_neg, sqG_neg, map_pow]

/-! ### The hypotheses of the mirror estimate -/

/-- The hypotheses of row L2 at the level of the weight: bulk regime of the two x-classes, `v` restricted to
`ℤ` is `v_p` (`p` odd), integral constants, the coefficients `c ≡ 1` (`z = 1`), the mirror symmetry of the
class about `M/2`, the parity `net order of the class + Σ ord` odd (R odd), and the base `β` of the shifted
basis `q = x² − β` (`β = ρ² − ρp` for an even count, `ρ²` for an odd count). -/
structure L2Setup (v : AddValuation K (WithTop ℤ)) (conf : Conf) (Ω : ℤ → ℕ → K) (c : ℤ → K)
    (p : ℕ) (ρ M : ℤ) (β : K) : Prop where
  hB : Bulk v conf p ρ
  hB' : Bulk v conf p (-ρ)
  hpv : PAdicVal v p
  hp2 : ¬ p ∣ 2
  hΩ : ∀ a s, 0 ≤ v (Ω a s)
  hc1 : ∀ k, c k = 1
  hM : MirrorData conf p ρ M
  hpar : (conf.netC p ρ + ∑ b ∈ conf.pts, conf.ord b) % 2 = 1
  hβint : 0 ≤ v β
  hβ1 : ∀ a ∈ conf.cls p ρ, ((1 : ℤ) : WithTop ℤ) ≤ v ((a : K) ^ 2 - β)
  hβ2 : ∀ a ∈ conf.cls p ρ,
    ((2 : ℤ) : WithTop ℤ) ≤ v ((a : K) ^ 2 + ((M - a : ℤ) : K) ^ 2 - 2 * β)

lemma L2Setup.hsq {conf : Conf} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ M : ℤ} {β : K}
    (hS : L2Setup v conf Ω c p ρ M β) {a : ℤ} (ha : a ∈ conf.cls p ρ) :
    Bd v 1 (sqG β (a : K)) := by
  have h1 : ((1 - 1 : ℤ) : WithTop ℤ) ≤ v (2 * (a : K)) := by
    have := hS.hB.int (2 * a)
    simpa using this
  exact jetGerm_sq_bd (v := v) (a := (a : K)) (β := β) (A := 1) (by norm_num) (hS.hβ1 a ha) h1

lemma L2Setup.hsq_pow {conf : Conf} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ M : ℤ} {β : K}
    (hS : L2Setup v conf Ω c p ρ M β) {a : ℤ} (ha : a ∈ conf.cls p ρ) (W : ℕ) :
    Bd v (W : ℤ) ((sqG β (a : K)) ^ W) :=
  ((hS.hsq ha).pow W).mono (by omega)

lemma L2Setup.hc0 {conf : Conf} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ M : ℤ} {β : K}
    (hS : L2Setup v conf Ω c p ρ M β) : ∀ k, 0 ≤ v (c k) :=
  fun k => le_of_eq (by rw [hS.hc1 k, AddValuation.map_one])

lemma L2Setup.v_two {conf : Conf} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ M : ℤ} {β : K}
    (hS : L2Setup v conf Ω c p ρ M β) : v (2 : K) = 0 := by
  have h := hS.hpv.nat 2 (by norm_num)
  have hm : multiplicity p 2 = 0 := multiplicity_eq_zero_of_not_dvd hS.hp2
  rw [hm] at h
  simpa using h

/-! ### The pair estimate -/

theorem pair_est {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ M : ℤ} {β : K}
    {W : ℕ} (hS : L2Setup v conf Ω c p ρ M β) (hW : Even W) {a : ℤ} (ha : a ∈ conf.cls p ρ) :
    ((conf.netC p ρ + W - J + 1 : ℤ) : WithTop ℤ) ≤
      v (pairLoc conf J Ω c a ((sqG β (a : K)) ^ W) +
        pairLoc conf J Ω c (M - a) ((sqG β ((M - a : ℤ) : K)) ^ W)) := by
  have hB := hS.hB
  have hB' := hS.hB'
  have hM := hS.hM
  have ha' : M - a ∈ conf.cls p ρ := hM.mirP a ha
  have hord : conf.ord (M - a) = conf.ord a := hM.mirO a ha
  have hm : conf.poleOrd (M - a) = conf.poleOrd a := by unfold Conf.poleOrd; rw [hord]
  by_cases hneg : conf.ord a < 0
  swap
  · have h0 : conf.poleOrd a = 0 := by unfold Conf.poleOrd; omega
    unfold pairLoc
    rw [hm, h0, readJetU_apply, readJetU_apply]
    simp [AddValuation.map_zero]
  have hmz : ((conf.poleOrd a : ℕ) : ℤ) = -conf.ord a := by unfold Conf.poleOrd; omega
  have hNa := Na_add conf p ρ ha
  have hNa' := Na_add conf p ρ ha'
  have hUa : Bd v (conf.netC p ρ - conf.ord a) (conf.Ureg a) := (Ureg_bd hB ha).mono (by omega)
  have hUa' : Bd v (conf.netC p ρ - conf.ord a) (conf.Ureg (M - a)) :=
    (Ureg_bd hB ha').mono (by omega)
  -- the congruence of the regular factors
  have hU := Ureg_mirror hB hM ha
  have hSg : (∑ b ∈ conf.pts.erase (M - a), (if b ∈ conf.cls p ρ then conf.ord b else 0)) =
      conf.netC p ρ - conf.ord a := by omega
  rw [hSg] at hU
  -- the congruence of the test germs
  have hg1 : Bd v 1 (sqG β ((M - a : ℤ) : K)) := hS.hsq ha'
  have hg2 : Bd v 1 (-(negSubHom (sqG β (a : K)))) := ((hS.hsq ha).negSub).neg
  have hg12 : BdC v 1 (sqG β ((M - a : ℤ) : K)) (-(negSubHom (sqG β (a : K)))) := by
    unfold BdC
    have hx1 : ((1 : ℤ) : WithTop ℤ) ≤ v (((M - a - a : ℤ)) : K) := by
      have := hB.dvd (M - a) a (by
        rw [(Conf.mem_cls.mp ha').2, (Conf.mem_cls.mp ha).2])
      simpa using this
    have e : sqG β ((M - a : ℤ) : K) - -(negSubHom (sqG β (a : K))) =
        PowerSeries.C ((a : K) ^ 2 + ((M - a : ℤ) : K) ^ 2 - 2 * β) +
          PowerSeries.C (2 * (((M - a - a : ℤ)) : K)) * PowerSeries.X +
          PowerSeries.C (2 : K) * PowerSeries.X ^ 2 := by
      rw [sqG_eq, sqG_eq, sub_neg_eq_add]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, negSubHom_X, negSubHom_C, map_ofNat,
        Int.cast_sub] <;> ring
    rw [e]
    refine bd_quad (A := 1 + 1) ?_ ?_ ?_
    · simpa using hS.hβ2 a ha
    · have h2 : (0 : WithTop ℤ) ≤ v (2 : K) := le_of_eq hS.v_two.symm
      rw [AddValuation.map_mul]
      have := add_le_add h2 hx1
      simpa using this
    · have := hB.int 2
      simpa using this
  have hgW := BdC.pow hg1 hg2 hg12 W
  have e2 : (-(negSubHom (sqG β (a : K)))) ^ W = negSubHom ((sqG β (a : K)) ^ W) := by
    rw [Even.neg_pow hW, map_pow]
  rw [e2] at hgW
  have hSS : BdC v ((W : ℤ) * 1 + (conf.netC p ρ - conf.ord a))
      ((sqG β ((M - a : ℤ) : K)) ^ W * conf.Ureg (M - a))
      (PowerSeries.C (sg (conf.netC p ρ - conf.ord a) : K) *
        negSubHom ((sqG β (a : K)) ^ W * conf.Ureg a)) := by
    have hh := BdC.mul (hg1.pow W)
      ((hUa.negSub).const_mul (c := (sg (conf.netC p ρ - conf.ord a) : K)) (v_sg _)) hgW hU
    have e : negSubHom ((sqG β (a : K)) ^ W) * (PowerSeries.C (sg (conf.netC p ρ - conf.ord a) : K) *
        negSubHom (conf.Ureg a)) = PowerSeries.C (sg (conf.netC p ρ - conf.ord a) : K) *
        negSubHom ((sqG β (a : K)) ^ W * conf.Ureg a) := by
      rw [map_mul]; ring
    rw [e] at hh
    exact hh
  have hSa : Bd v ((W : ℤ) * 1 + (conf.netC p ρ - conf.ord a))
      ((sqG β (a : K)) ^ W * conf.Ureg a) :=
    ((hS.hsq ha).pow W).mul hUa
  -- the two sums
  unfold pairLoc
  rw [hm, readJetU_eq, readJetU_eq]
  have hna' : -(M - a) ∈ conf.cls p (-ρ) := (mem_cls_neg hM).mpr (by rw [neg_neg]; exact ha')
  have hwt' : ∀ t < conf.poleOrd a, ((-(((J : ℤ) + 1) + (t : ℤ)) : ℤ) : WithTop ℤ) ≤
      v (pairWt conf J Ω c (M - a) t) := fun t _ =>
    pairWt_ge hB hB' hS.hΩ hS.hc0 ha' hna' t
  have hSge : ∑ b ∈ conf.pts.erase a, conf.ord b = ∑ b ∈ conf.pts, conf.ord b - conf.ord a :=
    Finset.sum_erase_eq_sub (Conf.mem_cls.mp ha).1
  have hSge' : ∑ b ∈ conf.pts.erase (M - a), conf.ord b = ∑ b ∈ conf.pts.erase a, conf.ord b := by
    rw [Finset.sum_erase_eq_sub (Conf.mem_cls.mp ha').1, hord, hSge]
  have hww : ∀ t < conf.poleOrd a, ((-(((J : ℤ) + 1) + (t : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤
      v (pairWt conf J Ω c (M - a) t *
        ((sg (conf.netC p ρ - conf.ord a) : K) * (-1 : K) ^ (conf.poleOrd a - 1 - t)) +
        pairWt conf J Ω c a t) := by
    intro t ht
    have hs1 : 1 ≤ J + 1 + t := by omega
    have hd1 := Hh_cong (v := v) hS.hpv (hM.win1 a ha).symm (s := J + 1 + t) hs1
    have hd2 := Hh_cong (v := v) hS.hpv (hM.win2 a ha).symm (s := J + 1 + t) hs1
    have hcast : ((-(((J + 1 + t : ℕ) : ℤ)) + 1 : ℤ) : WithTop ℤ) =
        ((-(((J : ℤ) + 1) + (t : ℤ)) + 1 : ℤ) : WithTop ℤ) := by
      congr 1 <;> push_cast <;> try ring
    rw [hcast] at hd1 hd2
    have hpar2 : ((conf.netC p ρ - conf.ord a) + ∑ b ∈ conf.pts.erase a, conf.ord b) % 2 = 1 := by
      rw [hSge]
      have := hS.hpar
      omega
    have hεσ := sg_eq_neg_of_odd (K := K) hpar2
    unfold pairWt
    rw [hm, hSge']
    simp only [jetWeight, hrat_one hS.hc1]
    refine weight_cong (v := v) (hS.hB.int _) (v_sg _) (v_sg _) (v_negone_pow _) (hS.hΩ _ _)
      (hS.hΩ _ _) (hS.hΩ _ _) (hS.hΩ _ _) ?_ hεσ (sg_mul_self _) ?_ hd1 hd2
    · have : ((-(((J : ℤ) + 1) + (t : ℤ)) + 1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) :=
        WithTop.coe_le_coe.mpr (by omega)
      simpa using this
    · rw [← mul_pow]
      simp
  have hfin := pair_bound (m := conf.poleOrd a) (w := pairWt conf J Ω c a)
    (w' := pairWt conf J Ω c (M - a)) (A := (W : ℤ) * 1 + (conf.netC p ρ - conf.ord a))
    (B := (J : ℤ) + 1) (ε := (sg (conf.netC p ρ - conf.ord a) : K)) hSa hSS hwt' hww
  refine le_trans (WithTop.coe_le_coe.mpr ?_) hfin
  omega

/-! ### Summing over the class -/

lemma sum_mirror_bound {α : Type*} (S : Finset α) (σ : α → α) (hσ : ∀ a ∈ S, σ a ∈ S)
    (hinv : ∀ a ∈ S, σ (σ a) = a) (F : α → K) (e : WithTop ℤ) (h2 : v (2 : K) = 0)
    (hb : ∀ a ∈ S, e ≤ v (F a + F (σ a))) : e ≤ v (∑ a ∈ S, F a) := by
  have hs : ∑ a ∈ S, F (σ a) = ∑ a ∈ S, F a :=
    Finset.sum_nbij' σ σ hσ hσ hinv hinv (fun a _ => rfl)
  have h1 : (2 : K) * ∑ a ∈ S, F a = ∑ a ∈ S, (F a + F (σ a)) := by
    rw [Finset.sum_add_distrib, hs]
    ring
  have h3 : v ((2 : K) * ∑ a ∈ S, F a) = v (∑ a ∈ S, F a) := by
    rw [AddValuation.map_mul, h2, zero_add]
  rw [← h3, h1]
  exact AddValuation.map_le_sum v fun a ha => hb a ha

/-- The y-class form on the polynomial `(x² − β)^W` is the sum of the combined local forms. -/
lemma refl_sum_eq {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ M : ℤ} {β : K}
    (hS : L2Setup v conf Ω c p ρ M β) (W : ℕ) :
    (classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ))
        (polyGerms ((Polynomial.X ^ 2 - Polynomial.C β) ^ W)) =
      ∑ a ∈ conf.cls p ρ, pairLoc conf J Ω c a ((sqG β (a : K)) ^ W) := by
  rw [LinearMap.add_apply]
  unfold classFormG
  rw [formG_apply, formG_apply, sum_cls_neg hS.hM, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [readJet_pair hS.hM.symP hS.hM.symO a (polyGerms ((Polynomial.X ^ 2 - Polynomial.C β) ^ W))
    (polyGerm_sq_neg β W a), polyGerm_sq_pow]

/-- **Even total degree: one more than the generic bound.** -/
theorem refl_entry_even {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ M : ℤ}
    {β : K} (hS : L2Setup v conf Ω c p ρ M β) {W : ℕ} (hW : Even W) :
    ((conf.netC p ρ + W - J + 1 : ℤ) : WithTop ℤ) ≤
      v ((classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ))
        (polyGerms ((Polynomial.X ^ 2 - Polynomial.C β) ^ W))) := by
  rw [refl_sum_eq hS W]
  refine sum_mirror_bound (conf.cls p ρ) (fun a => M - a) (fun a ha => hS.hM.mirP a ha)
    (fun a _ => by simp) (fun a => pairLoc conf J Ω c a ((sqG β (a : K)) ^ W)) _ hS.v_two ?_
  intro a ha
  exact pair_est hS hW ha

/-- **The generic bound** `v ≥ N_C − J + W` for the y-class (both x-classes). -/
theorem refl_entry_odd {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ M : ℤ}
    {β : K} (hS : L2Setup v conf Ω c p ρ M β) (W : ℕ) :
    ((conf.netC p ρ + W - J : ℤ) : WithTop ℤ) ≤
      v ((classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ))
        (polyGerms ((Polynomial.X ^ 2 - Polynomial.C β) ^ W))) := by
  have e1 := classFormG_val (J := J) (Γ := polyGerms ((Polynomial.X ^ 2 - Polynomial.C β) ^ W))
    (W := (W : ℤ)) hS.hB hS.hΩ hS.hc0
    (fun a ha => by rw [polyGerm_sq_pow]; exact hS.hsq_pow ha W)
  have e2 := classFormG_val (J := J) (Γ := polyGerms ((Polynomial.X ^ 2 - Polynomial.C β) ^ W))
    (W := (W : ℤ)) hS.hB' hS.hΩ hS.hc0
    (fun a ha => by
      have hneg : -a ∈ conf.cls p ρ := (mem_cls_neg hS.hM).mp ha
      have e : (sqG β (a : K)) ^ W = negSubHom ((sqG β (((-a : ℤ)) : K)) ^ W) := by
        rw [map_pow, ← sqG_neg, Int.cast_neg, neg_neg]
      rw [polyGerm_sq_pow, e]
      exact (hS.hsq_pow hneg W).negSub)
  rw [netC_neg_eq hS.hM] at e2
  rw [LinearMap.add_apply]
  exact le_trans (le_min e1 e2) (AddValuation.map_add v _ _)

theorem refl_entry {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ M : ℤ}
    {β : K} (hS : L2Setup v conf Ω c p ρ M β) (r s : ℕ) :
    ((conf.netC p ρ - J + (2 * ((r / 2 : ℕ) : ℤ) + 1) + 2 * ((s / 2 : ℕ) : ℤ) : ℤ) :
        WithTop ℤ) ≤
      v ((classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ))
        (polyGerms ((Polynomial.X ^ 2 - Polynomial.C β) ^ (r + s)))) := by
  by_cases h : (r + s) % 2 = 0
  · have := refl_entry_even (J := J) hS (W := r + s) (Nat.even_iff.mpr h)
    refine le_trans (WithTop.coe_le_coe.mpr ?_) this
    push_cast
    omega
  · have := refl_entry_odd (J := J) hS (r + s)
    refine le_trans (WithTop.coe_le_coe.mpr ?_) this
    push_cast
    omega

/-! ### The rank bound for the combined form -/

theorem sumForm_det_eq_zero {S : Finset ℤ} (m : ℤ → ℕ) (wt : ℤ → ℕ → K) (U : ℤ → PowerSeries K)
    {h : ℕ} (f g : Fin h → ℤ → PowerSeries K) {j : ℕ} (hj : ∑ a ∈ S, m a < j)
    (f' g' : Fin j → Fin h) :
    ((Matrix.of fun r s : Fin h => ∑ a ∈ S, readJetU (m a) (wt a) (U a)
      (f r a * g s a)).submatrix f' g').det = 0 := by
  have hfac : (Matrix.of fun r s : Fin h => ∑ a ∈ S, readJetU (m a) (wt a) (U a)
      (f r a * g s a)) =
      (Matrix.of fun (r : Fin h) (x : Σ a : S, Fin (m a.1)) =>
        PowerSeries.coeff (x.2 : ℕ) (f r x.1.1)) *
      (Matrix.of fun (x : Σ a : S, Fin (m a.1)) (s : Fin h) =>
        ∑ j ∈ range (m x.1.1), betaJ (m x.1.1) (wt x.1.1) (U x.1.1) (x.2 : ℕ) j *
          PowerSeries.coeff j (g s x.1.1)) := by
    ext r s
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [readJetU_mul, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (m a.1),
      PowerSeries.coeff i (f r a.1) * PowerSeries.coeff j (g s a.1) *
        betaJ (m a.1) (wt a.1) (U a.1) i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hfac]
  set A := (Matrix.of fun (r : Fin h) (x : Σ a : S, Fin (m a.1)) =>
    PowerSeries.coeff (x.2 : ℕ) (f r x.1.1)) with hA
  set Wm := (Matrix.of fun (x : Σ a : S, Fin (m a.1)) (s : Fin h) =>
    ∑ j ∈ range (m x.1.1), betaJ (m x.1.1) (wt x.1.1) (U x.1.1) (x.2 : ℕ) j *
      PowerSeries.coeff j (g s x.1.1)) with hW
  have e : (A * Wm).submatrix f' g' = (A.submatrix f' id) * (Wm.submatrix id g') := by
    ext i k
    simp [Matrix.mul_apply]
  rw [e, det_mul_expand]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hq : ¬ Function.Injective q := by
    intro hinj
    have := Fintype.card_le_of_injective q hinj
    rw [Fintype.card_sigma] at this
    simp only [Fintype.card_fin] at this
    rw [Finset.sum_coe_sort S (fun a => m a)] at this
    omega
  simp only [Function.Injective, not_forall] at hq
  obtain ⟨i, i', hii, hne⟩ := hq
  rw [Matrix.det_zero_of_column_eq hne (fun k => by simp [hii]), mul_zero]

theorem refl_det_zero {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ M : ℤ}
    {β : K} (hS : L2Setup v conf Ω c p ρ M β) {h j : ℕ}
    (hj : ∑ a ∈ conf.cls p ρ, conf.poleOrd a < j) (f' g' : Fin j → Fin h) :
    ((gramG (classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ))
      (qShiftFam (Polynomial.X ^ 2) β h)).submatrix f' g').det = 0 := by
  have hmat : gramG (classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ))
      (qShiftFam (Polynomial.X ^ 2) β h) =
      Matrix.of fun r s : Fin h => ∑ a ∈ conf.cls p ρ, readJetU (conf.poleOrd a)
        (pairWt conf J Ω c a) (conf.Ureg a)
        ((sqG β (a : K)) ^ (r : ℕ) * (sqG β (a : K)) ^ (s : ℕ)) := by
    ext r s
    simp only [gramG, Matrix.of_apply, qShiftFam]
    rw [refl_sum_eq hS ((r : ℕ) + (s : ℕ))]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold pairLoc
    rw [pow_add]
  rw [hmat]
  exact sumForm_det_eq_zero (S := conf.cls p ρ) (fun a => conf.poleOrd a)
    (fun a => pairWt conf J Ω c a) (fun a => conf.Ureg a)
    (fun r a => (sqG β (a : K)) ^ (r : ℕ)) (fun s a => (sqG β (a : K)) ^ (s : ℕ)) hj f' g'

/-! ### The rung relation -/

/-- **Row L2 on the weight (the lattice form of [ADD] Prop A.1 / [MP] M.1).**  In the monomial basis
`y^{r+s}`, `y = x²`, the y-class Gram matrix has the rung relation with the rungs
`e + 1 + 4⌊i/2⌋`, `e = N_C − J`. -/
theorem refl_L2_minorRel {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ M : ℤ}
    {β : K} (hS : L2Setup v conf Ω c p ρ M β) (h m : ℕ)
    (hm : min h (∑ a ∈ conf.cls p ρ, conf.poleOrd a) ≤ m) :
    MinorRel v (fun i : Fin m => (conf.netC p ρ - J) + (2 * (((i : ℕ) / 2 : ℕ) : ℤ) + 1) +
        2 * (((i : ℕ) / 2 : ℕ) : ℤ))
      (gramG (classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ))
        (qFam (Polynomial.X ^ 2) h)) := by
  have hrel := MinorRel.of_entries (v := v) (h := h) (m := m) (conf.netC p ρ - J)
    (fun i : ℕ => 2 * ((i / 2 : ℕ) : ℤ) + 1) (fun i : ℕ => 2 * ((i / 2 : ℕ) : ℤ))
    (fun a b hab => by simp only; omega) (fun a b hab => by simp only; omega)
    (gramG (classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ))
      (qShiftFam (Polynomial.X ^ 2) β h))
    (fun r s => by
      have := refl_entry (J := J) hS (r : ℕ) (s : ℕ)
      simpa [gramG, qShiftFam] using this)
    (fun j hj f g => by
      by_cases hjh : h < j
      · exact det_zero_of_card_lt (v := v) hjh _ f g
      · exact refl_det_zero hS (by omega) f g)
  rw [gram_pow_q _ (Polynomial.X ^ 2) β h]
  exact MinorRelOn.mul_integral (Umat_nonneg hS.hB.int hS.hβint h) (fun r s => by
    rw [Matrix.transpose_apply]; exact Umat_nonneg hS.hB.int hS.hβint h s r) hrel

lemma lin2_get (e : ℤ) (k : ℕ) (j : Fin (lin2 e k).length) :
    (lin2 e k).get j =
      e + (2 * (((j : ℕ) / 2 : ℕ) : ℤ) + 1) + 2 * (((j : ℕ) / 2 : ℕ) : ℤ) := by
  have h := getElem_ariL (fun i : ℕ => e + 1 + 4 * ((i / 2 : ℕ) : ℤ)) k (j : ℕ) j.2
  show (lin2 e k)[(j : ℕ)]'j.2 = _
  exact h.trans (by ring)

/-- The rung relation with the L2 list `lin2 e k` (the rungs `e + 1 + 4⌊i/2⌋`). -/
theorem rungRel_lin2 {m n : Type*} (e : ℤ) (k : ℕ) {H : Matrix m n K}
    (h : MinorRel v (fun i : Fin k => e + (2 * (((i : ℕ) / 2 : ℕ) : ℤ) + 1) +
      2 * (((i : ℕ) / 2 : ℕ) : ℤ)) H) : RungRel v (lin2 e k) H := by
  have hlen : k = (lin2 e k).length := by simp [lin2, ariL]
  refine MinorRel.of_equiv (finCongr hlen) (fun i => ?_) h
  have hv : (((finCongr hlen) i : Fin (lin2 e k).length) : ℕ) = (i : ℕ) := rfl
  show (lin2 e k).get ((finCongr hlen) i) = _
  rw [lin2_get, hv]

end Core

end

end CatalanCore.Uniform.Content.Generic.UR
