module

public import CatalanCore.GNV.GCharts

@[expose] public section

namespace CatalanCore.GNV

open Polynomial Matrix CatalanMeasure.Parametric CatalanCore.Uniform
open OAI.InternalCatalan (palindromicTransitionMatrix det_palindromicTransitionMatrix_ne_zero)

/-- The three signs, in the order of `gSeeds`. -/
def sigmaOf : Fin 3 → ℤ := ![0, 1, -1]

theorem gSeeds_eq (P : Parameters) (i : Fin 3) : gSeeds P i = gSeed P (sigmaOf i) := by
  fin_cases i <;> rfl

theorem not_dvd_of_natAbs_lt' {a : ℤ} {p : ℕ} (ha : a ≠ 0) (h : a.natAbs < p) :
    ¬ (p : ℤ) ∣ a := by
  intro hd
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natAbs_dvd_natAbs.mpr hd)
  simp only [Int.natAbs_natCast] at this
  omega

theorem natDegree_comp_eps {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (ε : ZMod p) (hε : ε ≠ 0) :
    (f.comp (C ε * X)).natDegree = f.natDegree := by
  rw [natDegree_comp, natDegree_C_mul_X ε hε, mul_one]

theorem eps_ne_zero (p : ℕ) [Fact p.Prime] : eps p ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

theorem g_nativeCharts (P : Parameters) (hP : Admissible P) {s : ℕ} (hs : 0 < s)
    (hdeg : ∀ i, (gSeeds P i).natDegree = P.n0 - P.g0)
    (m : Fin 3 → ℤ) (g : Fin 3 → ℤ[X]) (hm : ∀ i, m i ≠ 0)
    (hg : ∀ i, (g i).map (Int.castRingHom ℚ) =
      (gSeeds P i * C (gSeeds P i).leadingCoeff⁻¹).scaleRoots (m i : ℚ)) :
    ∃ bound : ℕ, ∀ (p : ℕ) [Fact p.Prime], bound < p → ∀ x : ℚ,
      Nonempty (PrimeDilationChart g p ((gFamily P s).evalQ (s * p) x)) ∨
        Nonempty (PrimeDilationChart (fun i : Fin 0 => i.elim0) p
          ((gFamily P s).evalQ (s * p) x)) := by
  have hD0 : 0 < P.n0 - P.g0 := by have := hP.2.2.2.2; omega
  have hne : ∀ i, gSeeds P i ≠ 0 := fun i h => by
    have := hdeg i
    rw [h, natDegree_zero] at this
    omega
  refine ⟨2 + P.H 1 + ∑ i : Fin 3, (((gSeeds P i).leadingCoeff.num).natAbs +
      (gSeeds P i).leadingCoeff.den + (m i).natAbs), ?_⟩
  intro p hpf hb x
  have hsum : ∀ i : Fin 3, ((gSeeds P i).leadingCoeff.num).natAbs +
      (gSeeds P i).leadingCoeff.den + (m i).natAbs ≤
      ∑ j : Fin 3, (((gSeeds P j).leadingCoeff.num).natAbs +
        (gSeeds P j).leadingCoeff.den + (m j).natAbs) :=
    fun i => Finset.single_le_sum (f := fun j : Fin 3 => ((gSeeds P j).leadingCoeff.num).natAbs +
        (gSeeds P j).leadingCoeff.den + (m j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hp2 : p ≠ 2 := by omega
  have hpH : P.H 1 < p := by omega
  have hHle : P.H 1 ≤ p := hpH.le
  have hnum : ∀ i, ¬ (p : ℤ) ∣ (gSeed P (sigmaOf i)).leadingCoeff.num := by
    intro i
    have h1 := hsum i
    rw [← gSeeds_eq]
    apply not_dvd_of_natAbs_lt'
    · exact Rat.num_ne_zero.mpr (leadingCoeff_ne_zero.mpr (hne i))
    · omega
  have hden : ∀ i, ¬ (p : ℤ) ∣ ((gSeed P (sigmaOf i)).leadingCoeff.den : ℤ) := by
    intro i
    have h1 := hsum i
    rw [← gSeeds_eq]
    apply not_dvd_of_natAbs_lt'
    · exact_mod_cast (gSeeds P i).leadingCoeff.den_nz
    · rw [Int.natAbs_natCast]; omega
  have hm' : ∀ i, (m i : ZMod p) ≠ 0 := by
    intro i hz
    have h1 := hsum i
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (m i) p).mp hz
    exact not_dvd_of_natAbs_lt' (hm i) (by omega) this
  let f : Fin 3 → (ZMod p)[X] := fun i => resSeed P p ((sigmaOf i : ℤ) : ZMod p)
  have hseed : ∀ i, ∃ u : (ZMod p)ˣ, f i =
      C (u : ZMod p) * ((g i).map (Int.castRingHom (ZMod p))).comp (C (m i : ZMod p) * X) := by
    intro i
    exact seed_model hp2 hHle (sigmaOf i) (hnum i) (hden i) (g i) (m i) (hm' i)
      (by rw [← gSeeds_eq]; exact hg i)
  have hε : eps p ≠ 0 := eps_ne_zero p
  have hdetA : (palindromicTransitionMatrix p).det ^ P.n0 ≠ 0 :=
    pow_ne_zero _ (det_palindromicTransitionMatrix_ne_zero hp2)
  let a : (ZMod p)ˣ := Units.mk0 _ hdetA
  let e : Fin 3 → ℕ := ![1, (p - 1) / 2, (p - 1) / 2]
  have hf0 : f 0 = resSeed P p 0 := by simp [f, sigmaOf]
  have hf1 : f 1 = resSeed P p 1 := by simp [f, sigmaOf]
  have hf2 : f 2 = resSeed P p (-1) := by simp [f, sigmaOf]
  have he0 : e 0 = 1 := rfl
  have he1 : e 1 = (p - 1) / 2 := rfl
  have he2 : e 2 = (p - 1) / 2 := rfl
  have hK : (pencilRes P p).det = C (a : ZMod p) *
      ∏ i, ((f i).comp (C (eps p) * X)) ^ e i := by
    rw [det_pencilRes hP hp2 hpH, Fin.prod_univ_three, hf0, hf1, hf2, he0, he1, he2, pow_one]
    simp only [a, Units.val_mk0, map_pow]
  obtain ⟨u, slope, hmodel⟩ := seedProduct_models_G f g m (eps p) hε hm' hseed a e
  have hred : (pencilZp P p).map PadicInt.toZMod = C (u : ZMod p) *
      ∏ i : Fin 3, (((g i).map (Int.castRingHom (ZMod p))).comp
        (C (slope i : ZMod p) * X + C 0)) ^ e i := by
    rw [pencilZp_map_residue hP hp2 hpH, hK, hmodel]
  have hD : P.n p - P.g p = (P.n0 - P.g0) * p := by
    simp only [Parameters.n, Parameters.g]
    rw [Nat.sub_mul]
  have hdegZ : (pencilZp P p).natDegree ≤ (P.n0 - P.g0) * p :=
    hD ▸ pencilZp_natDegree_le hP hp2 hpH
  -- exact degree of the residue product
  have hF : ∀ i, (f i).natDegree = P.n0 - P.g0 ∧ f i ≠ 0 := by
    intro i
    have h := resSeed_natDegree hp2 hHle (sigmaOf i) (hnum i) (hden i)
    rw [← gSeeds_eq] at h
    exact ⟨h.1.trans (hdeg i), h.2⟩
  have hFc : ∀ i, ((f i).comp (C (eps p) * X)).natDegree = P.n0 - P.g0 ∧
      (f i).comp (C (eps p) * X) ≠ 0 := by
    intro i
    have h1 : ((f i).comp (C (eps p) * X)).natDegree = P.n0 - P.g0 := by
      rw [natDegree_comp_eps _ _ hε, (hF i).1]
    refine ⟨h1, fun h0 => ?_⟩
    rw [h0, natDegree_zero] at h1
    omega
  have hprod : (∏ i, ((f i).comp (C (eps p) * X)) ^ e i).natDegree = (P.n0 - P.g0) * p ∧
      (∏ i, ((f i).comp (C (eps p) * X)) ^ e i) ≠ 0 := by
    rw [Fin.prod_univ_three]
    have h0 := hFc 0
    have h1 := hFc 1
    have h2 := hFc 2
    have n1 : ((f 1).comp (C (eps p) * X)) ^ e 1 ≠ 0 := pow_ne_zero _ h1.2
    have n2 : ((f 2).comp (C (eps p) * X)) ^ e 2 ≠ 0 := pow_ne_zero _ h2.2
    have n0' : ((f 0).comp (C (eps p) * X)) ^ e 0 ≠ 0 := pow_ne_zero _ h0.2
    refine ⟨?_, mul_ne_zero (mul_ne_zero n0' n1) n2⟩
    rw [natDegree_mul (mul_ne_zero n0' n1) n2, natDegree_mul n0' n1, natDegree_pow, natDegree_pow,
      natDegree_pow, h0.1, h1.1, h2.1]
    have h2m := two_m_add_one (p := p) hp2
    rw [he0, he1, he2]
    have hpp : (P.n0 - P.g0) * p = (P.n0 - P.g0) * (2 * ((p - 1) / 2) + 1) := by rw [h2m]
    rw [hpp]
    ring
  have hlead : ((pencilZp P p).map PadicInt.toZMod).coeff ((P.n0 - P.g0) * p) ≠ 0 := by
    rw [pencilZp_map_residue hP hp2 hpH, hK, coeff_C_mul]
    refine mul_ne_zero a.ne_zero ?_
    rw [← hprod.1, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hprod.2
  have hn : (p : ℚ) ^ (2 * P.n p) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hpf.out.ne_zero)
  have hmult : (algebraMap ℚ ℚ_[p] ((p : ℚ) ^ (2 * P.n p)))⁻¹ ≠ 0 :=
    inv_ne_zero ((_root_.map_ne_zero _).mpr hn)
  refine charts_of_integral_pencil g (pencilZp P p) ((P.n0 - P.g0) * p) hdegZ
    (algebraMap ℚ ℚ_[p] ((p : ℚ) ^ 2 * x))
    (algebraMap ℚ ℚ_[p] ((p : ℚ) ^ (2 * P.n p)))⁻¹ hmult ?_ u slope e hred hlead
  rw [pencilZp_eval hP hp2 hpH x, gFamily_evalQ P hs p x, map_mul, ← mul_assoc,
    inv_mul_cancel₀ ((_root_.map_ne_zero _).mpr hn), one_mul]

end CatalanCore.GNV
