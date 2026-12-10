module

public import CatalanCore.Uniform.Content.Generic.UR.Classes
public import CatalanCore.Uniform.Content.Generic.UR.Normaliser
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# C44, cells (R5, Theorem UR step 9): breakpoints and rational cell sums

* `NodeFamily.breaks_finite`, `PointForm.normBreaks_finite`, `decRoots_finite`, `cellBreaks_finite`:
  the structural breakpoints of `UR/Classes`, the breakpoints of the normaliser `UR/Normaliser` and the
  roots of the affine WF decision functions are finitely many on every window `[lo, hi]`, `lo > 0`.
* `CellData Φ`: a density `Φ(x)` (`x = p/n`) with rational breakpoints, finite on windows, that is
  affine with rational coefficients on every interval free of them (the property WF and the
  normaliser prove; `CellData.ofBreaks` builds it from `cellBreaks`).
* `cell_integral`: the integral of such a density between rational positive ends is a rational
  number (the cell sum is a finite sum of rationals).
-/

set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology Interval

namespace CatalanCore.Uniform.Content.Generic.UR

/-! ### Finiteness of the structural breakpoints on windows `x ≥ lo > 0` -/

/-- The constants of the `x`-coefficients of the forms of `formFam`. -/
def NodeFamily.vConsts (F : NodeFamily) : Finset ℚ := {0, 1, 1 / 2, F.cp}

/-- The constants of the `u`-coefficients: `0` and `±` the thresholds. -/
def NodeFamily.uConsts (F : NodeFamily) : Finset ℚ :=
  insert 0 (F.thresholdSet ∪ F.thresholdSet.image (fun T => -T))

lemma NodeFamily.formFam_u {F : NodeFamily} {f : Form} (hf : f ∈ F.formFam) : f.u ∈ F.uConsts := by
  unfold NodeFamily.uConsts
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  rcases hf with h | h | h | h | ⟨T, hT, q, h | h⟩
  · left; rw [h]
  · left; rw [h]
  · left; rw [h]
  · left; rw [h]
  · right; left; rw [h]; exact hT
  · right; right; exact ⟨T, hT, by rw [h]⟩

lemma NodeFamily.formFam_v {F : NodeFamily} {f : Form} (hf : f ∈ F.formFam) :
    ∃ c ∈ F.vConsts, ∃ z : ℤ, f.v = c + z := by
  unfold NodeFamily.vConsts
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hf with h | h | h | h | ⟨T, hT, q, h | h⟩
  · exact ⟨0, by simp, 0, by rw [h]; simp⟩
  · exact ⟨1, by simp, 0, by rw [h]; simp⟩
  · exact ⟨1 / 2, by simp, 0, by rw [h]; simp⟩
  · exact ⟨F.cp, by simp, 0, by rw [h]; simp⟩
  · exact ⟨0, by simp, -q, by rw [h]; simp⟩
  · exact ⟨0, by simp, q + 1, by rw [h]; push_cast; simp⟩

lemma finite_shift_ints (c : ℚ) (B : ℚ) : {d : ℚ | ∃ z : ℤ, d = c + z ∧ |d| ≤ B}.Finite := by
  refine ((Set.finite_Icc (⌊-B - c⌋) (⌈B - c⌉)).image (fun z : ℤ => c + (z : ℚ))).subset ?_
  rintro d ⟨z, rfl, hd⟩
  refine ⟨z, ⟨?_, ?_⟩, rfl⟩
  · have h2 : -B - c ≤ (z : ℚ) := by have := (abs_le.mp hd).1; linarith
    exact (Int.floor_mono h2).trans_eq (Int.floor_intCast z)
  · have h2 : (z : ℚ) ≤ B - c := by have := (abs_le.mp hd).2; linarith
    exact (Int.ceil_intCast z).symm.le.trans (Int.ceil_mono h2)

/-- The structural breakpoints are finite on every window `[lo, hi]` with `lo > 0`. -/
theorem NodeFamily.breaks_finite (F : NodeFamily) {lo : ℚ} (hlo : 0 < lo) (hi : ℚ) :
    (F.breaks ∩ Icc lo hi).Finite := by
  set Dset : Finset ℚ := (F.uConsts ×ˢ F.uConsts).image (fun p => p.2 - p.1) with hD
  set Umax : ℚ := ∑ d ∈ Dset, |d| with hU
  set B : ℚ := Umax / lo with hB
  have hDv : {d : ℚ | ∃ c ∈ F.vConsts, ∃ c' ∈ F.vConsts, ∃ z : ℤ,
      d = (c - c') + z ∧ |d| ≤ B}.Finite := by
    have : {d : ℚ | ∃ c ∈ F.vConsts, ∃ c' ∈ F.vConsts, ∃ z : ℤ, d = (c - c') + z ∧ |d| ≤ B} ⊆
        ⋃ cc ∈ (F.vConsts ×ˢ F.vConsts : Finset (ℚ × ℚ)),
          {d : ℚ | ∃ z : ℤ, d = (cc.1 - cc.2) + z ∧ |d| ≤ B} := by
      rintro d ⟨c, hc, c', hc', z, hz, hd⟩
      simp only [mem_iUnion]
      exact ⟨(c, c'), Finset.mem_product.mpr ⟨hc, hc'⟩, z, hz, hd⟩
    exact (Set.Finite.biUnion (Finset.finite_toSet _)
      (fun cc _ => finite_shift_ints _ _)).subset this
  refine (((Dset.finite_toSet).prod hDv).image (fun p : ℚ × ℚ => p.1 / p.2)).subset ?_
  rintro x ⟨⟨hx0, f, hf, g, hg, hfg, hx⟩, hxlo, _⟩
  obtain ⟨c, hc, z, hz⟩ := F.formFam_v hf
  obtain ⟨c', hc', z', hz'⟩ := F.formFam_v hg
  have hu1 := F.formFam_u hf
  have hu2 := F.formFam_u hg
  have hx' : x * (f.v - g.v) = g.u - f.u := by
    simp only [Form.eval] at hx; linarith
  have hvne : f.v - g.v ≠ 0 := by
    intro h
    apply hfg
    have hu : f.u = g.u := by rw [h, mul_zero] at hx'; linarith
    have hv : f.v = g.v := by linarith
    cases f; cases g
    simp only [Form.mk.injEq] at hu hv ⊢
    exact ⟨hu, hv⟩
  have hxe : x = (g.u - f.u) / (f.v - g.v) := by
    rw [← hx']; field_simp
  have hdmem : g.u - f.u ∈ Dset := by
    rw [hD]; exact Finset.mem_image.mpr ⟨(f.u, g.u), Finset.mem_product.mpr ⟨hu1, hu2⟩, rfl⟩
  have habs : |g.u - f.u| ≤ Umax := by
    rw [hU]; exact Finset.single_le_sum (f := fun d => |d|) (fun d _ => abs_nonneg d) hdmem
  have hvB : |f.v - g.v| ≤ B := by
    have h1 : |f.v - g.v| * x = |g.u - f.u| := by
      rw [← hx', abs_mul, abs_of_pos hx0]; ring
    rw [hB, le_div_iff₀ hlo]
    calc |f.v - g.v| * lo ≤ |f.v - g.v| * x := mul_le_mul_of_nonneg_left hxlo (abs_nonneg _)
      _ = |g.u - f.u| := h1
      _ ≤ Umax := habs
  refine ⟨(g.u - f.u, f.v - g.v), ⟨hdmem, ?_⟩, hxe.symm⟩
  exact ⟨c, hc, c', hc', z - z', by rw [hz, hz']; push_cast; ring, hvB⟩

/-- The norm breakpoints `x = D/m` are finite on every window `[lo, hi]` with `lo > 0`. -/
theorem PointForm.normBreaks_finite (P : PointForm) {lo : ℚ} (hlo : 0 < lo) (hi : ℚ) :
    (P.normBreaks ∩ Icc lo hi).Finite := by
  have hfin : {x : ℚ | ∃ np ∈ P.norm, ∃ m ∈ Finset.range (⌈np.pos P.H / lo⌉₊ + 1),
      x = np.pos P.H / m}.Finite := by
    have : {x : ℚ | ∃ np ∈ P.norm, ∃ m ∈ Finset.range (⌈np.pos P.H / lo⌉₊ + 1),
        x = np.pos P.H / m} = ⋃ np ∈ {np : NormPoint | np ∈ P.norm}, (fun m : ℕ => np.pos P.H / m) ''
          (Finset.range (⌈np.pos P.H / lo⌉₊ + 1) : Set ℕ) := by
      ext x
      simp only [mem_setOf_eq, mem_iUnion, mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨np, hnp, m, hm, rfl⟩; exact ⟨np, hnp, m, hm, rfl⟩
      · rintro ⟨np, hnp, m, hm, rfl⟩; exact ⟨np, hnp, m, hm, rfl⟩
    rw [this]
    exact Set.Finite.biUnion (List.finite_toSet P.norm)
      (fun np _ => (Finset.finite_toSet _).image _)
  refine hfin.subset ?_
  rintro x ⟨hx, hxlo, _⟩
  obtain ⟨hx0, np, hnp, m, hm, hxm⟩ := (mem_normBreaks_def P x).mp hx
  refine ⟨np, hnp, m, Finset.mem_range.mpr ?_, ?_⟩
  · have hm' : (0 : ℚ) < m := by exact_mod_cast hm
    have h1 : (m : ℚ) ≤ np.pos P.H / lo := by
      rw [le_div_iff₀ hlo]
      calc (m : ℚ) * lo ≤ m * x := mul_le_mul_of_nonneg_left hxlo hm'.le
        _ = np.pos P.H := by rw [mul_comm]; exact hxm
    have h2 : (m : ℚ) ≤ (⌈np.pos P.H / lo⌉₊ : ℚ) := h1.trans (Nat.le_ceil _)
    have : m ≤ ⌈np.pos P.H / lo⌉₊ := by exact_mod_cast h2
    omega
  · have hm' : (0 : ℚ) < m := by exact_mod_cast hm
    rw [← hxm]; field_simp

/-- The roots of a finite family of affine decision functions `u + v x` (`v ≠ 0`). -/
def decRoots (dec : Finset Form) : Set ℚ :=
  {x | 0 < x ∧ ∃ f ∈ dec, f.v ≠ 0 ∧ f.eval x = 0}

theorem decRoots_finite (dec : Finset Form) : (decRoots dec).Finite := by
  have : decRoots dec ⊆ ⋃ f ∈ dec, {-(f.u / f.v)} := by
    rintro x ⟨_, f, hf, hv, h0⟩
    simp only [mem_iUnion, mem_singleton_iff]
    refine ⟨f, hf, ?_⟩
    simp only [Form.eval] at h0
    field_simp
    linarith
  exact (Set.Finite.biUnion (Finset.finite_toSet _) (fun f _ => Set.finite_singleton _)).subset this

/-! ### Cells: a density affine between breakpoints has a rational cell sum -/

/-- The breakpoints of a density: the structural breaks of the node family, the breaks of the
normaliser and the roots of the affine WF decision functions. -/
def cellBreaks (F : NodeFamily) (P : PointForm) (dec : Finset Form) : Set ℚ :=
  F.breaks ∪ P.normBreaks ∪ decRoots dec

theorem cellBreaks_finite (F : NodeFamily) (P : PointForm) (dec : Finset Form) {lo : ℚ}
    (hlo : 0 < lo) (hi : ℚ) : (cellBreaks F P dec ∩ Icc lo hi).Finite := by
  have h1 := F.breaks_finite hlo hi
  have h2 := P.normBreaks_finite hlo hi
  have h3 := (decRoots_finite dec).inter_of_left (Icc lo hi)
  have : cellBreaks F P dec ∩ Icc lo hi ⊆
      (F.breaks ∩ Icc lo hi) ∪ (P.normBreaks ∩ Icc lo hi) ∪ (decRoots dec ∩ Icc lo hi) := by
    rintro x ⟨(h | h) | h, hx⟩
    · exact Or.inl (Or.inl ⟨h, hx⟩)
    · exact Or.inl (Or.inr ⟨h, hx⟩)
    · exact Or.inr ⟨h, hx⟩
  exact ((h1.union h2).union h3).subset this

/-- **Cell data of a density `Φ(x)`** (`x = p/n`): breakpoints that are rational and finite on every
window `[lo, hi]`, `lo > 0`, and `Φ` affine with rational coefficients on every `x`-interval free of
breakpoints.  The affineness is the genuine property proved by WF (every decision is an affine
function whose roots are breakpoints) and by the normaliser (`phiNorm_affine_on_cell`). -/
structure CellData (Φ : ℝ → ℝ) where
  brk : Set ℝ
  rat : ∀ b ∈ brk, ∃ q : ℚ, (q : ℝ) = b
  fin : ∀ lo hi : ℝ, 0 < lo → (brk ∩ Icc lo hi).Finite
  affine : ∀ l r : ℝ, 0 < l → l < r → (∀ b ∈ brk, b ∉ Ioo l r) →
    ∃ A B : ℚ, ∀ x ∈ Ioo l r, Φ x = (A : ℝ) + (B : ℝ) * x

/-- The cell data of the breakpoints `cellBreaks F P dec` of the classes, the normaliser and the WF
decisions: the property to supply is "affine on every interval free of these breakpoints". -/
noncomputable def CellData.ofBreaks (F : NodeFamily) (P : PointForm) (dec : Finset Form)
    {Φ : ℝ → ℝ}
    (haff : ∀ l r : ℝ, 0 < l → l < r → (∀ b ∈ cellBreaks F P dec, (b : ℝ) ∉ Ioo l r) →
      ∃ A B : ℚ, ∀ x ∈ Ioo l r, Φ x = (A : ℝ) + (B : ℝ) * x) : CellData Φ where
  brk := (fun q : ℚ => (q : ℝ)) '' cellBreaks F P dec
  rat := by
    rintro b ⟨q, _, rfl⟩; exact ⟨q, rfl⟩
  fin := by
    intro lo hi hlo
    obtain ⟨a, ha⟩ : ∃ a : ℚ, (a : ℝ) ≤ lo ∧ 0 < a := by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
      exact ⟨q, hq2.le, by exact_mod_cast hq1⟩
    obtain ⟨b, hb⟩ := exists_rat_gt hi
    refine ((cellBreaks_finite F P dec ha.2 b).image (fun q : ℚ => (q : ℝ))).subset ?_
    rintro x ⟨⟨q, hq, rfl⟩, hx1, hx2⟩
    have h1 : (a : ℝ) ≤ (q : ℝ) := ha.1.trans hx1
    have h2 : (q : ℝ) ≤ (b : ℝ) := hx2.trans hb.le
    exact ⟨q, ⟨hq, by exact_mod_cast h1, by exact_mod_cast h2⟩, rfl⟩
  affine := by
    intro l r hl hlr hno
    refine haff l r hl hlr (fun b hb hb' => hno (b : ℝ) ⟨b, hb, rfl⟩ hb')

/-- An affine function has a rational integral between rational ends. -/
lemma affine_integral (A B lo hi : ℝ) :
    IntervalIntegrable (fun x : ℝ => A + B * x) volume lo hi ∧
      ∫ x in lo..hi, (A + B * x) = A * (hi - lo) + B * (hi ^ 2 - lo ^ 2) / 2 := by
  have h1 : IntervalIntegrable (fun _ : ℝ => A) volume lo hi := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x : ℝ => B * x) volume lo hi :=
    (intervalIntegral.intervalIntegrable_id).const_mul B
  refine ⟨h1.add h2, ?_⟩
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

/-- The cell sum: if `Φ` is affine between the breakpoints and `S` covers the breakpoints inside
`(lo, hi)`, the integral over `[lo, hi]` (rational ends) is a rational number. -/
theorem cell_integral {Φ : ℝ → ℝ} (cd : CellData Φ) :
    ∀ (n : ℕ) (lo hi : ℚ), 0 < lo → lo ≤ hi → ∀ S : Finset ℝ, S.card ≤ n →
      (∀ b ∈ cd.brk, (lo : ℝ) < b → b < hi → b ∈ S) →
      IntervalIntegrable Φ volume (lo : ℝ) (hi : ℝ) ∧ ∃ q : ℚ, ∫ x in (lo : ℝ)..(hi : ℝ), Φ x = q := by
  have affine_case : ∀ lo hi : ℚ, 0 < lo → lo ≤ hi →
      (∀ b ∈ cd.brk, ¬ ((lo : ℝ) < b ∧ b < hi)) →
      IntervalIntegrable Φ volume (lo : ℝ) (hi : ℝ) ∧
        ∃ q : ℚ, ∫ x in (lo : ℝ)..(hi : ℝ), Φ x = q := by
    intro lo hi hlo hle hno
    rcases hle.eq_or_lt with heq | hlt
    · subst heq
      exact ⟨IntervalIntegrable.refl, 0, by simp⟩
    · have hlo' : (0 : ℝ) < lo := by exact_mod_cast hlo
      have hlt' : (lo : ℝ) < hi := by exact_mod_cast hlt
      obtain ⟨A, B, hAB⟩ := cd.affine lo hi hlo' hlt' (fun b hb hb' => hno b hb hb')
      have hae : ∀ᵐ x : ℝ, x ∈ Ι (lo : ℝ) (hi : ℝ) → Φ x = (A : ℝ) + (B : ℝ) * x := by
        have : ∀ᵐ x : ℝ, x ≠ hi := by rw [ae_iff]; simp
        filter_upwards [this] with x hx hmem
        rw [Set.uIoc_of_le hlt'.le] at hmem
        exact hAB x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩
      obtain ⟨hi1, hi2⟩ := affine_integral (A : ℝ) (B : ℝ) lo hi
      refine ⟨?_, A * (hi - lo) + B * (hi ^ 2 - lo ^ 2) / 2, ?_⟩
      · have hh : (fun x : ℝ => (A : ℝ) + (B : ℝ) * x) =ᵐ[volume.restrict (Ioc (lo : ℝ) (hi : ℝ))] Φ :=
          (ae_restrict_iff' measurableSet_Ioc).mpr (by
            filter_upwards [hae] with x hx hmem
            exact (hx (by rwa [Set.uIoc_of_le hlt'.le])).symm)
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt'.le).mpr
          (((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt'.le).mp hi1).congr_fun_ae hh)
      · rw [intervalIntegral.integral_congr_ae hae, hi2]
        push_cast; ring
  intro n
  induction n with
  | zero =>
    intro lo hi hlo hle S hS hcov
    refine affine_case lo hi hlo hle (fun b hb hb' => ?_)
    have := hcov b hb hb'.1 hb'.2
    have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    simp [h0] at this
  | succ n ih =>
    intro lo hi hlo hle S hS hcov
    by_cases hb : ∃ b ∈ cd.brk, (lo : ℝ) < b ∧ b < hi
    · obtain ⟨b, hbk, hb1, hb2⟩ := hb
      obtain ⟨q, rfl⟩ := cd.rat b hbk
      have hq1 : lo < q := by exact_mod_cast hb1
      have hq2 : q < hi := by exact_mod_cast hb2
      have hbS : (q : ℝ) ∈ S := hcov _ hbk hb1 hb2
      have hcard : (S.erase (q : ℝ)).card ≤ n := by
        have := Finset.card_erase_of_mem hbS
        omega
      have hq0 : 0 < q := lt_trans hlo hq1
      obtain ⟨i1, q1, e1⟩ := ih lo q hlo hq1.le (S.erase (q : ℝ)) hcard (fun b' hb' h1 h2 => by
        refine Finset.mem_erase.mpr ⟨ne_of_lt h2, hcov b' hb' h1 (by
          have : ((q : ℚ) : ℝ) < hi := by exact_mod_cast hq2
          linarith)⟩)
      obtain ⟨i2, q2, e2⟩ := ih q hi hq0 hq2.le (S.erase (q : ℝ)) hcard (fun b' hb' h1 h2 => by
        refine Finset.mem_erase.mpr ⟨ne_of_gt h1, hcov b' hb' (by
          have : (lo : ℝ) < ((q : ℚ) : ℝ) := by exact_mod_cast hq1
          linarith) h2⟩)
      refine ⟨i1.trans i2, q1 + q2, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2]
      push_cast; ring
    · exact affine_case lo hi hlo hle (fun b hb0 hb' => hb ⟨b, hb0, hb'.1, hb'.2⟩)

end CatalanCore.Uniform.Content.Generic.UR
