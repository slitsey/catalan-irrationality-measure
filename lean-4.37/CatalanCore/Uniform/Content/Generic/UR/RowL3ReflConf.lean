module

public import CatalanCore.Uniform.Content.Generic.UR.RowL3Conf
public import CatalanCore.Uniform.Content.Generic.UR.RowL3ReflAlg
public import CatalanCore.Uniform.Content.Generic.UR.FamilyFormRefl
public import CatalanCore.Uniform.Content.Generic.UR.FamilyRankRefl

@[expose] public section

/-!
# Row L3 on the reflected spine, at the level of a configuration ([F1] Props 3.2, 3.3, A4, A5)

A symmetric configuration (`b ∈ pts → −b ∈ pts`, `ord (−b) = ord b`), a y-class `ρ` (the two x-classes `ρ` and
`−ρ`, `p ∤ 2ρ`) with ONE pole pair `a`, `−a`.  The Gram matrix `H` of `ℒ_ρ + ℒ_{−ρ}` on the even powers
splits `H = B + C` with `C` integral and `B` of rank `≤ cap = min(L, Σ_{ξ ∈ W_a ∪ W_{−a}} (J + 1 − o_ξ)₊)`:
the alive part at the pole pair is a functional of the `y`-jets of order `< L` at `a²` (the mirror poles are
counted once), and the alive part at the windows reads the `x`-jets of order `≤ J − o_ξ` at the window points
of both mirror poles.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Polynomial

section ReflConf

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- The cap of the reflected single-pole class: `min(L, cap_window(a) + cap_window(−a))`. -/
def capReflConf (conf : Conf) (J p : ℕ) (a : ℤ) : ℕ :=
  min (conf.poleOrd a) (capWin conf J p a + capWin conf J p (-a))

lemma class_poly_split {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ a : ℤ}
    (h : L3Hyp v conf p ρ a) (g : Polynomial K) :
    classFormG conf J Ω c p ρ (polyGerms g) =
      aliveE conf J c p a g + restE conf J Ω c p a g := by
  rw [classFormG_single h]
  unfold aliveE restE
  rw [← readJetU_add]
  show readJetU (conf.poleOrd a) (jetWeight J Ω c a (conf.win a)) (conf.Ureg a) _ = _
  rw [funext fun t => jetWeight_split J Ω c p a (conf.win a) t]
  rfl

lemma L3Hyp.mirror {conf : Conf} {p : ℕ} {ρ a : ℤ} (h : L3Hyp v conf p ρ a)
    (h' : Bulk v conf p (-ρ)) (hpts : ∀ b ∈ conf.pts, -b ∈ conf.pts)
    (hord : ∀ b, conf.ord (-b) = conf.ord b) : L3Hyp v conf p (-ρ) (-a) where
  bulk := h'
  padic := h.padic
  mem := Conf.mem_cls.mpr ⟨hpts a (Conf.mem_cls.mp h.mem).1,
    (emod_neg_iff p a (-ρ)).mpr (by rw [neg_neg]; exact (Conf.mem_cls.mp h.mem).2)⟩
  neg := by rw [hord]; exact h.neg
  single := fun b hb hne => by
    have hb' := Conf.mem_cls.mp hb
    have hmem : -b ∈ conf.cls p ρ := Conf.mem_cls.mpr ⟨hpts b hb'.1, (emod_neg_iff p b ρ).mpr hb'.2⟩
    have := h.single (-b) hmem (fun e => hne (by omega))
    rw [hord] at this
    exact this

lemma v_add_nonneg' {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) : 0 ≤ v (x + y) :=
  le_trans (le_min hx hy) (v.map_add _ _)

lemma poleOrd_neg_eq {conf : Conf} (hord : ∀ b, conf.ord (-b) = conf.ord b) (a : ℤ) :
    conf.poleOrd (-a) = conf.poleOrd a := by
  unfold Conf.poleOrd; rw [hord]

/-- **The window rank for the mirror pair.** -/
theorem winJets_pair_minor_zero (conf : Conf) (J : ℕ) (c : ℤ → K) (p : ℕ) (a : ℤ) (d d' : ℕ)
    (hh : ℕ) (j : ℕ) (hj : capWin conf J p a + capWin conf J p (-a) < j) (f g : Fin j → Fin hh) :
    ((Matrix.of fun r s : Fin hh =>
        winJets conf J c p a d ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ)))) +
        winJets conf J c p (-a) d' ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ))))
        ).submatrix f g).det = 0 := by
  classical
  set W1 := (winPts p (conf.win a)).filter (fun i => zOrd conf a i ≤ J) with hW1
  set W2 := (winPts p (conf.win (-a))).filter (fun i => zOrd conf (-a) i ≤ J) with hW2
  refine hankel_sq_minor_zero (σ := ↥W1 ⊕ ↥W2)
    (Sum.elim (fun x => (((x : ℕ) : ℤ) : K) + ((a : ℤ) : K))
      (fun x => (((x : ℕ) : ℤ) : K) + (((-a : ℤ)) : K)))
    (Sum.elim (fun x => J - zOrd conf a x) (fun x => J - zOrd conf (-a) x))
    (Sum.elim (fun x m => winBeta conf J c a d x m) (fun x m => winBeta conf J c (-a) d' x m)) _ ?_ j ?_ f g
  · intro r s
    simp only [Matrix.of_apply, winJets, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [← hW1, ← hW2]
    congr 1
    · exact (Finset.sum_coe_sort W1 (fun i => ∑ m ∈ Finset.range (J - zOrd conf a i + 1),
        winBeta conf J c a d i m *
          (Polynomial.taylor ((((i : ℤ)) : K) + ((a : ℤ) : K))
            ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ))))).coeff m)).symm
    · exact (Finset.sum_coe_sort W2 (fun i => ∑ m ∈ Finset.range (J - zOrd conf (-a) i + 1),
        winBeta conf J c (-a) d' i m *
          (Polynomial.taylor ((((i : ℤ)) : K) + (((-a : ℤ)) : K))
            ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ))))).coeff m)).symm
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_coe_sort W1 (fun i => J - zOrd conf a i + 1),
      Finset.sum_coe_sort W2 (fun i => J - zOrd conf (-a) i + 1), hW1, hW2, capWin_sum, capWin_sum]
    exact hj

/-- **Row L3 on the reflected spine at the level of a configuration**, for any monotone base list `w` valid for
the whole matrix (the L1 list `e + 2i`, or the L2 list `e + 1 + 4⌊i/2⌋`). -/
theorem ur_L3_refl_conf_gen {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ a : ℤ}
    (hpts : ∀ b ∈ conf.pts, -b ∈ conf.pts) (hord : ∀ b, conf.ord (-b) = conf.ord b)
    (h : L3Hyp v conf p ρ a) (h' : Bulk v conf p (-ρ)) (hΩ : ∀ a s, 0 ≤ v (Ω a s))
    (hc : ∀ k, 0 ≤ v (c k)) (hh N : ℕ) (hN : min hh (conf.poleOrd a) ≤ N) (cc : ℕ)
    (hcc : capReflConf conf J p a ≤ cc) (w : ℕ → ℤ)
    (hw : Monotone w)
    (hbase : MinorRel v (fun i : Fin hh => w i)
      (gramG (classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ)) (qFam (Polynomial.X ^ 2) hh))) :
    MinorRel v (fun i : Fin N => cappedRung w (min cc hh) i)
      (gramG (classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ)) (qFam (Polynomial.X ^ 2) hh)) := by
  have h2 := h.mirror h' hpts hord
  set H := gramG (classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ))
    (qFam (Polynomial.X ^ 2) hh) with hHdef
  obtain ⟨d, hd⟩ : ∃ d, conf.poleOrd a = d + 1 := ⟨conf.poleOrd a - 1, by
    have := h.neg
    unfold Conf.poleOrd
    omega⟩
  have hd' : conf.poleOrd (-a) = d + 1 := by rw [poleOrd_neg_eq hord]; exact hd
  have hEntry : ∀ r s : Fin hh, H r s =
      (aliveE conf J c p a ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ))))
        + restE conf J Ω c p a ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ)))))
      + (aliveE conf J c p (-a) ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ))))
        + restE conf J Ω c p (-a) ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ))))) := by
    intro r s
    simp only [hHdef, gramG, Matrix.of_apply, qFam, LinearMap.add_apply]
    rw [← pow_mul, class_poly_split h, class_poly_split h2]
  have hz : ∀ j, N < j → ∀ f g : Fin j → Fin hh, (H.submatrix f g).det = 0 := by
    intro j hj f g
    by_cases hjh : hh < j
    · exact card_zero hjh H f g
    · have hq : H = gramG (classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ))
          (prodFam (fun r : Fin hh => polyGerms (expand K 2 ((X : K[X]) ^ (r : ℕ))))
            (fun s : Fin hh => polyGerms (expand K 2 ((X : K[X]) ^ (s : ℕ))))) := by
        rw [hHdef, qFam_eq_prodFam]
      rw [hq]
      refine reflGram_det_eq_zero hpts hord J Ω c p ρ _ _
        (fun s a k => germ_symm_expand ((X : K[X]) ^ (s : ℕ)) a k) ?_ f g
      rw [sum_poleOrd_single h]
      omega
  have hmin : min cc hh ≤ hh := min_le_right _ _
  by_cases hcase : conf.poleOrd a ≤ capWin conf J p a + capWin conf J p (-a)
  · have hcap : capReflConf conf J p a = conf.poleOrd a := min_eq_left hcase
    set B : Matrix (Fin hh) (Fin hh) K := Matrix.of fun r s =>
      aliveE conf J c p a ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ))))
      + aliveE conf J c p (-a) ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ)))) with hB
    refine capped_minorRel w hw hmin H B (H - B) (by abel) ?_ ?_ hz hbase
    · intro r s
      have e1 : (H - B) r s =
          restE conf J Ω c p a ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ))))
          + restE conf J Ω c p (-a) ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ)))) := by
        rw [Matrix.sub_apply, hEntry, hB, Matrix.of_apply]; ring
      rw [e1]
      exact v_add_nonneg' (rest_int h hΩ hc _ (intPoly_taylor_X_pow h _))
        (rest_int h2 hΩ hc _ (intPoly_taylor_X_pow h2 _))
    · intro j hj f g
      by_cases hjh : hh < j
      · exact card_zero hjh B f g
      · have hj1 : capReflConf conf J p a < j := by omega
        have hj' : d + 1 < j := by omega
        obtain ⟨α, hα⟩ := readJetU_jets (conf.poleOrd a) (wtAlive J c p a (conf.win a)) (conf.Ureg a)
        obtain ⟨β, hβ⟩ := readJetU_jets (conf.poleOrd (-a)) (wtAlive J c p (-a) (conf.win (-a)))
          (conf.Ureg (-a))
        refine hankel_sq_pair_minor_zero (((a : ℤ)) : K) (((-a : ℤ)) : K)
          (by push_cast; ring) d α β B ?_ j hj' f g
        intro r s
        rw [hB, Matrix.of_apply]
        unfold aliveE
        rw [hα, hβ, hd, hd']
        congr 1
        · exact Finset.sum_congr rfl fun m _ => by rw [Polynomial.coeff_coe]
        · exact Finset.sum_congr rfl fun m _ => by rw [Polynomial.coeff_coe]
  · have hcap : capReflConf conf J p a = capWin conf J p a + capWin conf J p (-a) :=
      min_eq_right (by omega)
    set B : Matrix (Fin hh) (Fin hh) K := Matrix.of fun r s =>
      winJets conf J c p a d ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ))))
      + winJets conf J c p (-a) d ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ)))) with hB
    refine capped_minorRel w hw hmin H B (H - B) (by abel) ?_ ?_ hz hbase
    · intro r s
      obtain ⟨E, hE, hEq⟩ := alive_window (J := J) h hc
        ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ))))
        (intPoly_taylor_X_pow h _) d hd
      obtain ⟨E', hE', hEq'⟩ := alive_window (J := J) h2 hc
        ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ))))
        (intPoly_taylor_X_pow h2 _) d hd'
      have e1 : (H - B) r s = (E + restE conf J Ω c p a
            ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ)))))
          + (E' + restE conf J Ω c p (-a)
            ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ))))) := by
        rw [Matrix.sub_apply, hEntry, hB, Matrix.of_apply]
        have a1 : aliveE conf J c p a ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ))))
            = winJets conf J c p a d ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ)))) + E :=
          hEq
        have a2 : aliveE conf J c p (-a) ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ))))
            = winJets conf J c p (-a) d ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ)))) + E' :=
          hEq'
        rw [a1, a2]; ring
      rw [e1]
      exact v_add_nonneg' (v_add_nonneg' hE (rest_int h hΩ hc _ (intPoly_taylor_X_pow h _)))
        (v_add_nonneg' hE' (rest_int h2 hΩ hc _ (intPoly_taylor_X_pow h2 _)))
    · intro j hj f g
      by_cases hjh : hh < j
      · exact card_zero hjh B f g
      · have hj1 : capReflConf conf J p a < j := by omega
        have hj' : capWin conf J p a + capWin conf J p (-a) < j := by omega
        exact winJets_pair_minor_zero conf J c p a d d hh j hj' f g

/-- **Row L3, reflected spine, first-order base `e + 2i`** (the L1 list of the whole y-class). -/
theorem ur_L3_refl_conf {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ a : ℤ}
    (hpts : ∀ b ∈ conf.pts, -b ∈ conf.pts) (hord : ∀ b, conf.ord (-b) = conf.ord b)
    (h : L3Hyp v conf p ρ a) (h' : Bulk v conf p (-ρ)) (hsym : conf.netC p ρ = conf.netC p (-ρ))
    (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k)) (hh N : ℕ)
    (hN : min hh (conf.poleOrd a) ≤ N) :
    MinorRel v (fun i : Fin N => cappedRung (fun i : ℕ => (conf.netC p ρ - J) + 2 * (i : ℤ))
        (min (capReflConf conf J p a) hh) i)
      (gramG (classFormG conf J Ω c p ρ + classFormG conf J Ω c p (-ρ)) (qFam (Polynomial.X ^ 2) hh)) :=
  ur_L3_refl_conf_gen hpts hord h h' hΩ hc hh N hN _ le_rfl _
    (fun i j hij => by
      have : (i : ℤ) ≤ j := by exact_mod_cast hij
      show _ + 2 * (i : ℤ) ≤ _ + 2 * (j : ℤ)
      omega)
    (reflHankel_minorRel h.bulk h' hsym hΩ hc hh)

end ReflConf

end CatalanCore.Uniform.Content.Generic.UR
