module

public import CatalanCore.Uniform.Content.Generic.UR.LocalForm
public import CatalanCore.Uniform.Content.Generic.UR.RowL4Heine

@[expose] public section

/-!
# Row L4, frame A: the class form of a simple-pole class is a point-mass form (spec §3.4, A9)

For a class whose points have net order `≥ −1` (simple poles; zeros contribute nothing), `ℒ_C` is the point-mass
sum `Σ_{a pole} ω_a ev_a` with `ω_a = jetWeight J Ω c a (win a) 0 · U_a(0)`.  Every simple pole has
`v ω_a ≥ N_C − J` (the window part has `v ≥ −(J+1)`, `Ureg_bd` gives `U_a(0)`); an early pole (a window
`N_a < p`, whose window sum is `v`-integral because the integers `1 ≤ i < p` are units) has
`v ω_a ≥ N_C + 1 = e + J + 1`.  The early set `E` is a parameter.  `heine_frameA` then gives the frame-A list
`(e + 2i)_{i<ℓ}`, `(e + J + 1 + 2i)` for the Gram matrix on the monomial family.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

noncomputable section

section FrameA

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- The point-mass weight `ω_a = (−1)^{\underline J}(Ω − hrat) · U_a(0)` of a simple pole. -/
def Conf.omega (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (a : ℤ) : K :=
  jetWeight J Ω c a (conf.win a) 0 * PowerSeries.coeff 0 (conf.Ureg a)

/-- The simple poles of the class `ρ mod p`. -/
def Conf.simplePoles (conf : Conf) (p : ℕ) (ρ : ℤ) : Finset ℤ :=
  (conf.cls p ρ).filter fun a => conf.ord a = -1

lemma readJet_simple (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (a : ℤ)
    (ha : conf.ord a = -1) (Γ : PowerSeries K) :
    conf.readJet J Ω c a Γ = conf.omega J Ω c a * PowerSeries.coeff 0 Γ := by
  have hm : conf.poleOrd a = 1 := by unfold Conf.poleOrd; omega
  unfold Conf.readJet Conf.omega
  rw [hm, readJetU_apply]
  simp [mul_assoc]

lemma readJet_nonpole (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (a : ℤ)
    (ha : 0 ≤ conf.ord a) (Γ : PowerSeries K) : conf.readJet J Ω c a Γ = 0 := by
  have hm : conf.poleOrd a = 0 := by unfold Conf.poleOrd; omega
  unfold Conf.readJet
  rw [hm, readJetU_apply]
  simp

/-- **The class Gram matrix on monomials is a point-mass Hankel sum.** -/
lemma classMat_entry (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (p : ℕ) (ρ : ℤ) (h : ℕ)
    (hs : ∀ a ∈ conf.cls p ρ, -1 ≤ conf.ord a) (r s : Fin h) :
    gramG (classFormG conf J Ω c p ρ) (monoFam K h) r s
      = ∑ a ∈ conf.simplePoles p ρ, conf.omega J Ω c a * (a : K) ^ ((r : ℕ) + s) := by
  simp only [gramG, Matrix.of_apply, classFormG, formG_apply, monoFam, polyGerms,
    LinearMap.pi_apply, Conf.simplePoles]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases h1 : conf.ord a = -1
  · rw [if_pos h1, readJet_simple conf J Ω c a h1]
    have key : PowerSeries.coeff 0 (jetGerm (a : K) ((Polynomial.X : Polynomial K) ^ ((r : ℕ) + s)))
        = (a : K) ^ ((r : ℕ) + s) := by
      simp only [jetGerm, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk]
      rw [Polynomial.taylor_coeff_zero]; simp
    rw [key]
  · rw [if_neg h1, readJet_nonpole conf J Ω c a (by have := hs a ha; omega)]

lemma omega_ge_late {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ : ℤ}
    (hB : Bulk v conf p ρ) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k)) {a : ℤ}
    (ha : a ∈ conf.cls p ρ) (hord : conf.ord a = -1) :
    ((conf.netC p ρ - J : ℤ) : WithTop ℤ) ≤ v (conf.omega J Ω c a) := by
  unfold Conf.omega
  rw [AddValuation.map_mul]
  have h1 := jetWeight_ge (v := v) (J := J) hB.int hΩ hc (a := a) (N := conf.win a) (hB.win_ub a ha) 0
  have h2 := Ureg_bd hB ha 0
  have hN := Na_add conf p ρ ha
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  rw [← WithTop.coe_add]
  congr 1
  omega

/-- The window sum of a pole with `N < p` is `v`-integral: the integers `1 ≤ i < p` are units. -/
lemma hrat_nonneg_of_lt {c : ℤ → K} {p : ℕ} (hv : PAdicVal v p) (hc : ∀ k, 0 ≤ v (c k)) {a : ℤ}
    {N : ℕ} (hN : N < p) (s : ℕ) : 0 ≤ v (hrat c a N s) := by
  unfold hrat
  refine AddValuation.map_le_sum v fun i hi => ?_
  have hi' := Finset.mem_Icc.mp hi
  rw [AddValuation.map_mul]
  have h0 : v (((i : ℤ)) : K) = 0 := by
    rw [Int.cast_natCast]
    exact v_nat_eq_zero_of_lt hv (by omega) (by omega)
  have h1 : v ((((i : ℤ)) : K) ^ (-(s : ℤ))) = 0 := by
    rw [zpow_neg, zpow_natCast, AddValuation.map_inv, AddValuation.map_pow, h0]
    simp
  rw [h1, add_zero]
  exact hc _

lemma omega_ge_early {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ : ℤ}
    (hB : Bulk v conf p ρ) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k)) (hv : PAdicVal v p)
    {a : ℤ} (ha : a ∈ conf.cls p ρ) (hord : conf.ord a = -1) (hw : conf.win a < p) :
    ((conf.netC p ρ + 1 : ℤ) : WithTop ℤ) ≤ v (conf.omega J Ω c a) := by
  unfold Conf.omega
  rw [AddValuation.map_mul]
  have h2 := Ureg_bd hB ha 0
  have hN := Na_add conf p ρ ha
  have h1 : (0 : WithTop ℤ) ≤ v (jetWeight J Ω c a (conf.win a) 0) := by
    unfold jetWeight
    rw [AddValuation.map_mul]
    have h3 : (0 : WithTop ℤ) ≤ v (Ω a (J + 1 + 0) - hrat c a (conf.win a) (J + 1 + 0)) :=
      AddValuation.map_le_sub v (hΩ _ _) (hrat_nonneg_of_lt hv hc hw _)
    exact add_nonneg (hB.int _) h3
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  rw [zero_add]
  congr 1
  omega

lemma sum_equivFin (S : Finset ℤ) (f : ℤ → K) :
    ∑ a ∈ S, f a = ∑ k : Fin S.card, f ((S.equivFin.symm k : S) : ℤ) := by
  rw [← Finset.sum_coe_sort S f]
  exact (Equiv.sum_comp S.equivFin.symm (fun i : S => f i)).symm

/-- **Frame A, row L4 (spec §3.4).**  For a bulk class of simple poles (all net orders `≥ −1`) with integral
constants and coefficients, and any set `E` of early simple poles (window `< p`), the class Gram matrix on the
monomial family satisfies `MinorRel` with the list `(e + 2i)_{i<ℓ}` followed by `(e + J + 1 + 2i)`,
`e = N_C − J`, `ℓ = #(simple poles ∖ E)` and the tail the `ε = #E` early poles.  Pure consequence of the
point-mass structure and Heine's lemma. -/
theorem frameA_minorRel {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ : ℤ} (h : ℕ)
    (hB : Bulk v conf p ρ) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k))
    (hv : PAdicVal v p) (hs : ∀ a ∈ conf.cls p ρ, -1 ≤ conf.ord a)
    (E : Finset ℤ) (hE : ∀ a ∈ E, a ∈ conf.cls p ρ ∧ conf.ord a = -1 ∧ conf.win a < p)
    (ℓ ε : ℕ) (hℓ : ((conf.simplePoles p ρ).filter fun a => a ∉ E).card = ℓ) (hε : E.card = ε) :
    MinorRel v (fun i : Fin (ℓ + ε) =>
      (if (i : ℕ) < ℓ then conf.netC p ρ - J else (conf.netC p ρ - J) + (J : ℤ) + 1) + 2 * ((i : ℕ) : ℤ))
      (gramG (classFormG conf J Ω c p ρ) (monoFam K h)) := by
  classical
  set late := (conf.simplePoles p ρ).filter (fun a => a ∉ E) with hlate
  have hEsub : E ⊆ conf.simplePoles p ρ := fun a ha => by
    obtain ⟨h1, h2, _⟩ := hE a ha
    exact Finset.mem_filter.mpr ⟨h1, h2⟩
  have hearly : (conf.simplePoles p ρ).filter (fun a => ¬ a ∉ E) = E := by
    ext a
    simp only [Finset.mem_filter, not_not]
    exact ⟨fun h => h.2, fun h => ⟨hEsub h, h⟩⟩
  have hcardE : E.card = ε := hε
  subst hℓ
  subst hε
  set ℓ := late.card
  set ε := E.card
  let eL : Fin ℓ → ℤ := fun k => ((late.equivFin.symm k : late) : ℤ)
  let eE : Fin ε → ℤ := fun k => ((E.equivFin.symm k : E) : ℤ)
  let idx : ℕ → ℤ := fun k =>
    if hk : k < ℓ then eL ⟨k, hk⟩ else if hk2 : k - ℓ < ε then eE ⟨k - ℓ, hk2⟩ else 0
  have hL : ∀ k : Fin ℓ, eL k ∈ late := fun k => (late.equivFin.symm k).2
  have hE' : ∀ k : Fin ε, eE k ∈ E := fun k => (E.equivFin.symm k).2
  have idx_lt : ∀ k : Fin ℓ, idx (k : ℕ) = eL k := fun k => by simp [idx, k.2]
  have idx_ge : ∀ j : Fin ε, idx (ℓ + (j : ℕ)) = eE j := fun j => by
    simp [idx, j.2]
  have memS_late : ∀ a ∈ late, a ∈ conf.cls p ρ ∧ conf.ord a = -1 := fun a ha => by
    have := Finset.mem_filter.mp (Finset.mem_filter.mp ha).1
    exact ⟨this.1, this.2⟩
  let ω' : ℕ → K := fun k => conf.omega J Ω c (idx k)
  let x' : ℕ → K := fun k => ((idx k : ℤ) : K)
  have hmat : gramG (classFormG conf J Ω c p ρ) (monoFam K h) = pointHankel (ℓ + ε) ω' x' h := by
    ext r s
    rw [classMat_entry conf J Ω c p ρ h hs r s]
    simp only [pointHankel, Matrix.of_apply]
    rw [Fin.sum_univ_add]
    have hsplit := Finset.sum_filter_add_sum_filter_not (conf.simplePoles p ρ)
      (fun a => a ∉ E) (fun a => conf.omega J Ω c a * (a : K) ^ ((r : ℕ) + s))
    rw [← hsplit, hearly]
    congr 1
    · refine (sum_equivFin late (fun a => conf.omega J Ω c a * (a : K) ^ ((r : ℕ) + s))).trans
        (Finset.sum_congr rfl fun k _ => ?_)
      simp only [ω', x', Fin.coe_castAdd, idx_lt, eL]
    · refine (sum_equivFin E (fun a => conf.omega J Ω c a * (a : K) ^ ((r : ℕ) + s))).trans
        (Finset.sum_congr rfl fun j _ => ?_)
      simp only [ω', x', Fin.coe_natAdd, idx_ge, eE]
  rw [hmat]
  have hdvd : ∀ a ∈ conf.cls p ρ, (1 : WithTop ℤ) ≤ v ((a : K) - (ρ : K)) := fun a ha => by
    have := hB.dvd a ρ (Conf.mem_cls.mp ha).2
    simpa using this
  refine heine_frameA ℓ ε h (conf.netC p ρ - J) J ω' x' (ρ : K) (hB.int ρ) ?_ ?_ ?_
  · intro k hk
    simp only [ω', idx, dif_pos hk]
    obtain ⟨h1, h2⟩ := memS_late _ (hL ⟨k, hk⟩)
    exact omega_ge_late hB hΩ hc h1 h2
  · intro k hk1 hk2
    have hk3 : k - ℓ < ε := by omega
    have : idx k = eE ⟨k - ℓ, hk3⟩ := by
      simp only [idx, dif_neg (by omega : ¬ k < ℓ), dif_pos hk3]
    simp only [ω', this]
    obtain ⟨h1, h2, h3⟩ := hE _ (hE' ⟨k - ℓ, hk3⟩)
    refine le_trans (le_of_eq ?_)
      (omega_ge_early (J := J) (Ω := Ω) (c := c) hB hΩ hc hv h1 h2 h3)
    congr 1; ring
  · intro k hk
    simp only [x']
    by_cases hkl : k < ℓ
    · have : idx k = eL ⟨k, hkl⟩ := idx_lt ⟨k, hkl⟩
      rw [this]
      exact hdvd _ (memS_late _ (hL _)).1
    · have hk3 : k - ℓ < ε := by omega
      have : idx k = eE ⟨k - ℓ, hk3⟩ := by
        simp only [idx, dif_neg hkl, dif_pos hk3]
      rw [this]
      exact hdvd _ (hE _ (hE' _)).1

end FrameA

end

end CatalanCore.Uniform.Content.Generic.UR
