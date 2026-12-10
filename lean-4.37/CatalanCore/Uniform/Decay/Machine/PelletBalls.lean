module

public import CatalanCore.Uniform.Decay.Machine.TaylorBalls
public import CatalanCore.Uniform.Decay.Machine.Pellet

@[expose] public section

/-!# The ball Pellet test (DF05 T63 support)

`pelletCheck` is the integer form of Pellet's criterion on the ball Taylor coefficients `w_j` of a
polynomial at a centre: with the radius `R = r / S`, `Σ_{j≠k} (|w_j| + rad_j) R^j < (|w_k| - rad_k) R^k`,
all terms multiplied by `S^(M+1)` so that every quantity is a natural number. `pelletCheck_sound`: if the
balls contain the coefficients of `Wp` and the test passes, `Wp` has exactly `k` roots (with multiplicity)
in the closed disc of centre `c` and radius `R`.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.Machine.Eval Polynomial TaylorBalls

/-- The `j`-th upper term of the Pellet test: `(|w_j| + rad_j) r^j S^(M-j)`. -/
def pelletUp (S M : ℕ) (w : List FBall) (r j : ℕ) : ℕ :=
  ((w.getD j FBall.zero).l1 + (w.getD j FBall.zero).rad) * r ^ j * S ^ (M - j)

/-- The lower term of the Pellet test: `(|w_k| - rad_k) r^k S^(M-k)`. -/
def pelletLow (S M : ℕ) (w : List FBall) (r k : ℕ) : ℕ :=
  ((max (w.getD k FBall.zero).re.natAbs (w.getD k FBall.zero).im.natAbs) -
    (w.getD k FBall.zero).rad) * r ^ k * S ^ (M - k)

/-- The Pellet test on ball Taylor coefficients `w` (`S^(M+1)`-scaled naturals). -/
def pelletCheck (S M : ℕ) (w : List FBall) (r k : ℕ) : Bool :=
  decide (((List.range (M + 1)).filter fun j => j ≠ k).foldl
    (fun s j => s + pelletUp S M w r j) 0 < pelletLow S M w r k)

namespace PelletBalls

theorem taylorShift_length_le (S : ℕ) (c : FBall) :
    ∀ (L : ℕ) (as : List FBall), (taylorShift S c L as).length ≤ L := by
  intro L
  induction L with
  | zero => intro as; simp [taylorShift]
  | succ L ih =>
    intro as
    cases as with
    | nil => simp [taylorShift]
    | cons a l =>
      simp only [taylorShift, List.length_cons]
      have := ih (horPass S c (a :: l)).dropLast
      omega

theorem foldl_add_eq (f : ℕ → ℕ) : ∀ (l : List ℕ) (a : ℕ),
    l.foldl (fun s j => s + f j) a = a + (l.map f).sum := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons j l ih => intro a; simp [List.foldl_cons, ih, add_assoc]

theorem list_sum_filter_range (f : ℕ → ℕ) (n k : ℕ) :
    (((List.range n).filter fun j => j ≠ k).map f).sum = ∑ j ∈ (Finset.range n).erase k, f j := by
  have hnd : ((List.range n).filter fun j => j ≠ k).Nodup := List.nodup_range.filter _
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext j
  simp [Finset.mem_erase, List.mem_filter, List.mem_range, and_comm]

theorem ofDesc_reverse_map_range (f : ℕ → ℂ) : ∀ M : ℕ,
    ofDesc ((List.range M).map f).reverse = ∑ k ∈ Finset.range M, C (f k) * X ^ k := by
  intro M
  induction M with
  | zero => simp [ofDesc]
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.reverse_append, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append]
    simp only [ofDesc, List.length_reverse, List.length_map, List.length_range, ih]
    ring

theorem ball_norm_upper {S : ℕ} (hS : 0 < S) {b : FBall} {t : ℂ} (h : b.Contains S t) :
    ‖t‖ ≤ ((b.l1 + b.rad : ℕ) : ℝ) / S := by
  have h1 := FBall.norm_cen_le hS b
  have h2 : ‖t - b.cen S‖ ≤ (b.rad : ℝ) / S := h
  calc ‖t‖ = ‖(t - b.cen S) + b.cen S‖ := by rw [sub_add_cancel]
    _ ≤ ‖t - b.cen S‖ + ‖b.cen S‖ := norm_add_le _ _
    _ ≤ (b.rad : ℝ) / S + (b.l1 : ℝ) / S := add_le_add h2 h1
    _ = ((b.l1 + b.rad : ℕ) : ℝ) / S := by push_cast; ring

theorem ball_norm_lower {S : ℕ} (hS : 0 < S) {b : FBall} {t : ℂ} (h : b.Contains S t) :
    ((max b.re.natAbs b.im.natAbs - b.rad : ℕ) : ℝ) / S ≤ ‖t‖ := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have h2 : ‖t - b.cen S‖ ≤ (b.rad : ℝ) / S := h
  have hre := Complex.abs_re_le_norm (b.cen S)
  have him := Complex.abs_im_le_norm (b.cen S)
  have e1 : |(b.cen S).re| = ((b.re.natAbs : ℕ) : ℝ) / S := by
    rw [FBall.cen_re, abs_div, abs_of_pos hSr, ← natAbs_cast]
  have e2 : |(b.cen S).im| = ((b.im.natAbs : ℕ) : ℝ) / S := by
    rw [FBall.cen_im, abs_div, abs_of_pos hSr, ← natAbs_cast]
  have hcen : ((max b.re.natAbs b.im.natAbs : ℕ) : ℝ) / S ≤ ‖b.cen S‖ := by
    rcases le_total b.re.natAbs b.im.natAbs with hle | hle
    · rw [max_eq_right hle, ← e2]; exact him
    · rw [max_eq_left hle, ← e1]; exact hre
  have h3 : ‖b.cen S‖ - ‖t - b.cen S‖ ≤ ‖t‖ := by
    have := norm_sub_norm_le (b.cen S) t
    rw [norm_sub_rev] at this
    linarith
  by_cases hle : b.rad ≤ max b.re.natAbs b.im.natAbs
  · rw [Nat.cast_sub hle, sub_div]
    linarith [hcen, h3, h2]
  · have : max b.re.natAbs b.im.natAbs - b.rad = 0 := by omega
    rw [this]
    simp

theorem pelletCheck_sound {S : ℕ} (hS : 0 < S) (Wp : ℂ[X]) (M : ℕ) (hM : Wp.natDegree ≤ M)
    (as : List FBall)
    (hF : List.Forall₂ (fun b v => b.Contains S v) as ((List.range (M + 1)).map Wp.coeff))
    (cb : FBall) (r k : ℕ)
    (h : pelletCheck S M (taylorShift S cb (M + 1) as.reverse) r k = true) :
    (Wp.roots.filter fun z => ‖z - cb.cen S‖ ≤ (r : ℝ) / S).card = k := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hlen : as.length = M + 1 := by
    have := hF.length_eq; simpa using this
  have hrev := List.rel_reverse hF
  have hof : ofDesc ((List.range (M + 1)).map Wp.coeff).reverse = Wp := by
    rw [ofDesc_reverse_map_range]
    have := Polynomial.as_sum_range' Wp (M + 1) (by omega)
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial, ← this]
  have htay : ∀ j, j < M + 1 → ((taylorShift S cb (M + 1) as.reverse).getD j FBall.zero).Contains S
      ((Wp.comp (X + C (cb.cen S))).coeff j) := by
    intro j hj
    have := taylorShift_sound hS (cb := cb) (M + 1) as.reverse _ hrev (by simpa using hlen) j hj
    rwa [hof, taylor_apply] at this
  set c := cb.cen S with hc
  set w := taylorShift S cb (M + 1) as.reverse with hw_def
  have hwlen : w.length ≤ M + 1 := taylorShift_length_le S cb _ _
  unfold pelletCheck at h
  have h' := of_decide_eq_true h
  rw [foldl_add_eq, zero_add, list_sum_filter_range] at h'
  have hkM : k ≤ M := by
    by_contra hkM
    have hz : w.getD k FBall.zero = FBall.zero := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : w.length ≤ k)]
    unfold pelletLow at h'
    rw [hz] at h'
    simp [FBall.zero] at h'
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · subst hr0
    have hk0 : k = 0 := by
      by_contra hk0
      have : pelletLow S M w 0 k = 0 := by simp [pelletLow, zero_pow hk0]
      rw [this] at h'
      exact absurd h' (Nat.not_lt_zero _)
    subst hk0
    have hpos : 0 < (max (w.getD 0 FBall.zero).re.natAbs (w.getD 0 FBall.zero).im.natAbs) -
        (w.getD 0 FBall.zero).rad := by
      by_contra hnp
      have h0 : (max (w.getD 0 FBall.zero).re.natAbs (w.getD 0 FBall.zero).im.natAbs) -
          (w.getD 0 FBall.zero).rad = 0 := by omega
      have : pelletLow S M w 0 0 = 0 := by simp only [pelletLow, h0, zero_mul]
      rw [this] at h'
      exact absurd h' (Nat.not_lt_zero _)
    have hlow := ball_norm_lower hS (htay 0 (by omega))
    have hpos' : (0 : ℝ) < ((max (w.getD 0 FBall.zero).re.natAbs (w.getD 0 FBall.zero).im.natAbs -
        (w.getD 0 FBall.zero).rad : ℕ) : ℝ) / S := by
      have : (0 : ℝ) < ((max (w.getD 0 FBall.zero).re.natAbs (w.getD 0 FBall.zero).im.natAbs -
          (w.getD 0 FBall.zero).rad : ℕ) : ℝ) := by exact_mod_cast hpos
      positivity
    have hne : Wp.eval c ≠ 0 := by
      intro h0
      have : (Wp.comp (X + C c)).coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]; simpa using h0
      rw [this, norm_zero] at hlow
      linarith
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro z hz hle
    have hWp0 : Wp ≠ 0 := fun h0 => by rw [h0] at hz; simp at hz
    have hzr : Wp.eval z = 0 := (Polynomial.mem_roots hWp0).mp hz
    have hzc : z = c := by
      have : ‖z - c‖ ≤ 0 := by simpa using hle
      exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
    rw [hzc] at hzr
    exact hne hzr
  · set R : ℝ := (r : ℝ) / S with hR_def
    have hR : 0 < R := by
      have : (0 : ℝ) < r := by exact_mod_cast hrpos
      positivity
    have hS1 : (0 : ℝ) < (S : ℝ) ^ (M + 1) := by positivity
    have hupj : ∀ j ∈ Finset.range (M + 1), ‖(Wp.comp (X + C c)).coeff j‖ * R ^ j ≤
        (pelletUp S M w r j : ℝ) / (S : ℝ) ^ (M + 1) := by
      intro j hj
      have hjM : j ≤ M := by have := Finset.mem_range.mp hj; omega
      have hb := ball_norm_upper hS (htay j (Finset.mem_range.mp hj))
      calc ‖(Wp.comp (X + C c)).coeff j‖ * R ^ j
          ≤ (((w.getD j FBall.zero).l1 + (w.getD j FBall.zero).rad : ℕ) : ℝ) / S * R ^ j :=
            mul_le_mul_of_nonneg_right hb (pow_nonneg hR.le _)
        _ = (pelletUp S M w r j : ℝ) / (S : ℝ) ^ (M + 1) := by
            unfold pelletUp
            have e : (S : ℝ) ^ (M + 1) = (S : ℝ) ^ (M - j) * (S : ℝ) ^ (j + 1) := by
              rw [← pow_add]; congr 1; omega
            rw [e]
            push_cast
            simp only [hR_def, div_pow]
            field_simp
            ring
    have hlowk : (pelletLow S M w r k : ℝ) / (S : ℝ) ^ (M + 1) ≤
        ‖(Wp.comp (X + C c)).coeff k‖ * R ^ k := by
      have hb := ball_norm_lower hS (htay k (by omega))
      calc (pelletLow S M w r k : ℝ) / (S : ℝ) ^ (M + 1)
          = ((max (w.getD k FBall.zero).re.natAbs (w.getD k FBall.zero).im.natAbs -
              (w.getD k FBall.zero).rad : ℕ) : ℝ) / S * R ^ k := by
            unfold pelletLow
            have e : (S : ℝ) ^ (M + 1) = (S : ℝ) ^ (M - k) * (S : ℝ) ^ (k + 1) := by
              rw [← pow_add]; congr 1; omega
            rw [e]
            push_cast
            simp only [hR_def, div_pow]
            field_simp
            ring
        _ ≤ ‖(Wp.comp (X + C c)).coeff k‖ * R ^ k :=
            mul_le_mul_of_nonneg_right hb (pow_nonneg hR.le _)
    have hsum_nat : ((∑ j ∈ (Finset.range (M + 1)).erase k, pelletUp S M w r j : ℕ) : ℝ) <
        (pelletLow S M w r k : ℝ) := by exact_mod_cast h'
    have hineq : ∑ j ∈ (Finset.range (Wp.natDegree + 1)).erase k,
        ‖(Wp.comp (X + C c)).coeff j‖ * R ^ j < ‖(Wp.comp (X + C c)).coeff k‖ * R ^ k := by
      calc ∑ j ∈ (Finset.range (Wp.natDegree + 1)).erase k, ‖(Wp.comp (X + C c)).coeff j‖ * R ^ j
          ≤ ∑ j ∈ (Finset.range (M + 1)).erase k, ‖(Wp.comp (X + C c)).coeff j‖ * R ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset_erase _ (Finset.range_mono (by omega)))
              (fun _ _ _ => by positivity)
        _ ≤ ∑ j ∈ (Finset.range (M + 1)).erase k, (pelletUp S M w r j : ℝ) / (S : ℝ) ^ (M + 1) :=
            Finset.sum_le_sum fun j hj => hupj j (Finset.mem_of_mem_erase hj)
        _ = ((∑ j ∈ (Finset.range (M + 1)).erase k, pelletUp S M w r j : ℕ) : ℝ) /
              (S : ℝ) ^ (M + 1) := by rw [Nat.cast_sum, Finset.sum_div]
        _ < (pelletLow S M w r k : ℝ) / (S : ℝ) ^ (M + 1) := div_lt_div_of_pos_right hsum_nat hS1
        _ ≤ ‖(Wp.comp (X + C c)).coeff k‖ * R ^ k := hlowk
    exact Pellet.pellet_closed Wp c R hR k hineq

end PelletBalls

end CatalanCore.Uniform.Decay.Machine
