module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.PowerProductDecay
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.TupleDecay

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology CatalanMeasure.Parametric

def oneNominalPower (P : Parameters) : ℕ := P.n0 + P.b0 + P.q0 + P.g0 + P.h0

theorem tuple_g_real (P : Parameters) (j : ℕ) (o : Offset P) :
    ((Beta.tuple P j o).g : ℝ) = (P.g0 : ℝ) * j + (offset P o).g := by
  rw [StepsProof.tuple_add_offset]
  simp [StepsProof.addTuple, Beta.nominal, Parameters.g, offset]

theorem tuple_h_real (P : Parameters) (j : ℕ) (o : Offset P) :
    ((Beta.tuple P j o).h : ℝ) = (P.h0 : ℝ) * j + (offset P o).h := by
  rw [StepsProof.tuple_add_offset]
  simp [StepsProof.addTuple, Beta.nominal, Parameters.h, offset]

theorem tuple_C_h_real (P : Parameters) (j : ℕ) (o : Offset P) :
    (((Beta.tuple P j o).C + (Beta.tuple P j o).h : ℤ) : ℝ) =
      (oneNominalPower P : ℝ) * j + (((offset P o).C + (offset P o).h : ℤ) : ℝ) := by
  rw [StepsProof.tuple_add_offset]
  simp [StepsProof.addTuple, Beta.nominal, Parameters.C, Parameters.L, Parameters.n,
    Parameters.b, Parameters.q, Parameters.g, Parameters.h, oneNominalPower, offset] <;> ring

theorem eventually_one_offsets {P : Parameters} (hP : Admissible P) :
    ∀ᶠ j : ℕ in atTop, ∀ o : Offset P, (Beta.tuple P j o).Adm ∧
      3 ≤ (Beta.tuple P j o).h.toNat ∧ 2 ≤ (Beta.tuple P j o).q.toNat := by
  rw [Filter.eventually_all]
  intro o
  have hh0 : (0 : ℤ) < P.h0 := by exact_mod_cast hP.2.2.2.1
  have hq0 : (0 : ℤ) < P.q0 := by exact_mod_cast hP.2.2.1
  filter_upwards [StepsProof.eventually_tuple_adm hP o,
    StepsProof.eventually_affine_ge_one P.h0 ((offset P o).h - 2) hh0,
    StepsProof.eventually_affine_ge_one P.q0 ((offset P o).q - 1) hq0] with j hj hh hq
  have hhE : (Beta.tuple P j o).h = (P.h0 : ℤ) * j + (offset P o).h := by
    rw [StepsProof.tuple_add_offset]
    simp [StepsProof.addTuple, Beta.nominal, Parameters.h, offset]
  have hqE : (Beta.tuple P j o).q = (P.q0 : ℤ) * j + (offset P o).q := by
    rw [StepsProof.tuple_add_offset]
    simp [StepsProof.addTuple, Beta.nominal, Parameters.q, offset]
  exact ⟨hj, by omega, by omega⟩

noncomputable def oneRowScale (P : Parameters) (R : ℝ) (j : ℕ) (o : Offset P) : ℝ :=
  2 * (Real.pi + 1) * (2 : ℝ) ^ ((Beta.tuple P j o).C + (Beta.tuple P j o).h).toNat *
    (3 : ℝ) ^ (Beta.tuple P j o).g.toNat * R ^ ((Beta.tuple P j o).h.toNat - 3)

noncomputable def oneColumnScale (P : Parameters) (R : ℝ) (j : ℕ) (o : Offset P) : ℝ :=
  (2 : ℝ) ^ (Beta.tuple P j o).b.toNat * R ^ ((Beta.tuple P j o).q.toNat - 2)

theorem one_row_scale_decay {P : Parameters} (hP : Admissible P) {R : ℝ} (hR : 0 < R) (c : ℝ)
    (hr : (oneNominalPower P : ℝ) * Real.log 2 + (P.g0 : ℝ) * Real.log 3 +
      (P.h0 : ℝ) * Real.log R + c < 0) (o : Offset P) :
    Tendsto (fun j : ℕ => oneRowScale P R j o * Real.exp (c * j)) atTop (𝓝 0) := by
  have hN : ∀ᶠ j : ℕ in atTop,
      ((((Beta.tuple P j o).C + (Beta.tuple P j o).h).toNat : ℕ) : ℝ) =
        (oneNominalPower P : ℝ) * j + (((offset P o).C + (offset P o).h : ℤ) : ℝ) := by
    filter_upwards [StepsProof.eventually_tuple_adm hP o] with j hj
    obtain ⟨hn,hg,hgn,hb,hq,hh,hC⟩ := hj
    have hc : 0 ≤ (Beta.tuple P j o).C + (Beta.tuple P j o).h := by omega
    have he : ((((Beta.tuple P j o).C + (Beta.tuple P j o).h).toNat : ℕ) : ℝ) =
        (((Beta.tuple P j o).C + (Beta.tuple P j o).h : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc
    rw [he, tuple_C_h_real]
  have hG : ∀ᶠ j : ℕ in atTop, ((Beta.tuple P j o).g.toNat : ℝ) =
      (P.g0 : ℝ) * j + (offset P o).g := by
    filter_upwards [StepsProof.eventually_tuple_adm hP o] with j hj
    have he : ((Beta.tuple P j o).g.toNat : ℝ) = ((Beta.tuple P j o).g : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hj.2.1
    rw [he, tuple_g_real]
  have hH : ∀ᶠ j : ℕ in atTop, (((Beta.tuple P j o).h.toNat - 3 : ℕ) : ℝ) =
      (P.h0 : ℝ) * j + ((offset P o).h : ℝ) - 3 := by
    filter_upwards [eventually_one_offsets hP] with j hj
    have hh : 1 ≤ (Beta.tuple P j o).h := (hj o).1.2.2.2.2.2.1
    have he : ((Beta.tuple P j o).h.toNat : ℝ) = ((Beta.tuple P j o).h : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ (Beta.tuple P j o).h)
    rw [Nat.cast_sub (hj o).2.1, he, tuple_h_real]
    simp
  have hH' : ∀ᶠ j : ℕ in atTop, (((Beta.tuple P j o).h.toNat - 3 : ℕ) : ℝ) =
      (P.h0 : ℝ) * j + (((offset P o).h : ℝ) - 3) := by
    filter_upwards [hH] with j hj
    linarith
  have ht := affine_power_product_decay
    (fun j => ((Beta.tuple P j o).C + (Beta.tuple P j o).h).toNat)
    (fun j => (Beta.tuple P j o).g.toNat) (fun j => (Beta.tuple P j o).h.toNat - 3)
    (oneNominalPower P : ℝ) (P.g0 : ℝ) (P.h0 : ℝ)
    (((offset P o).C + (offset P o).h : ℤ) : ℝ) ((offset P o).g : ℝ) (((offset P o).h : ℝ) - 3)
    c 2 3 R (by norm_num) (by norm_num) hR hN hG hH' hr
  have hh := ht.const_mul (2 * (Real.pi + 1))
  simp only [mul_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall (fun j => by dsimp [oneRowScale]; ring)

theorem one_column_scale_decay {P : Parameters} (hP : Admissible P) {R : ℝ} (hR : 0 < R) (c : ℝ)
    (hr : (P.b0 : ℝ) * Real.log 2 + (P.q0 : ℝ) * Real.log R + c < 0) (o : Offset P) :
    Tendsto (fun j : ℕ => oneColumnScale P R j o * Real.exp (c * j)) atTop (𝓝 0) := by
  have hB : ∀ᶠ j : ℕ in atTop, ((Beta.tuple P j o).b.toNat : ℝ) =
      (P.b0 : ℝ) * j + (offset P o).b := by
    filter_upwards [StepsProof.eventually_tuple_adm hP o] with j hj
    have hb : 1 ≤ (Beta.tuple P j o).b := hj.2.2.2.1
    have he : ((Beta.tuple P j o).b.toNat : ℝ) = ((Beta.tuple P j o).b : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ (Beta.tuple P j o).b)
    rw [he, tuple_b_real]
  have hQ : ∀ᶠ j : ℕ in atTop, (((Beta.tuple P j o).q.toNat - 2 : ℕ) : ℝ) =
      (P.q0 : ℝ) * j + (((offset P o).q : ℝ) - 2) := by
    filter_upwards [eventually_one_offsets hP] with j hj
    have hq : 1 ≤ (Beta.tuple P j o).q := (hj o).1.2.2.2.2.1
    have he : ((Beta.tuple P j o).q.toNat : ℝ) = ((Beta.tuple P j o).q : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ (Beta.tuple P j o).q)
    rw [Nat.cast_sub (hj o).2.2, he, tuple_q_real]
    push_cast
    ring
  have ht := affine_power_product_decay
    (fun j => (Beta.tuple P j o).b.toNat) (fun _ => 0) (fun j => (Beta.tuple P j o).q.toNat - 2)
    (P.b0 : ℝ) 0 (P.q0 : ℝ) ((offset P o).b : ℝ) 0 (((offset P o).q : ℝ) - 2)
    c 2 3 R (by norm_num) (by norm_num) hR hB
    (Eventually.of_forall (fun j => by simp)) hQ (by simpa using hr)
  simpa only [oneColumnScale, pow_zero, mul_one] using ht

theorem one_row_scale_nonneg (P : Parameters) {R : ℝ} (hR : 0 ≤ R) (j : ℕ) (o : Offset P) :
    0 ≤ oneRowScale P R j o := by unfold oneRowScale; positivity

theorem one_column_scale_nonneg (P : Parameters) {R : ℝ} (hR : 0 ≤ R) (j : ℕ) (o : Offset P) :
    0 ≤ oneColumnScale P R j o := by unfold oneColumnScale; positivity

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
