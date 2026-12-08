module

public import CatalanCore.Uniform.Content.Machine.HeadSizePieces

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity

def GuardedDensity.IExpr.nodes : IExpr → ℕ
  | .coefficient _ => 1
  | .floor _ => 1
  | .add a b => 1 + a.nodes + b.nodes
  | .neg a => 1 + a.nodes
  | .mul a b => 1 + a.nodes + b.nodes
  | .mod a _ => 1 + a.nodes

def GuardedDensity.IExpr.jumps (envB : ℕ) (X U : ℚ) : IExpr → ℕ
  | .coefficient _ => 0
  | .floor a => a.jumps envB X U
  | .add a b => a.jumps envB X U + b.jumps envB X U
  | .neg a => a.jumps envB X U
  | .mul a b => a.jumps envB X U + b.jumps envB X U
  | .mod a _ => a.jumps envB X U

def GuardedDensity.Guard.nodes : Guard → ℕ
  | .affine _ _ => 1
  | .integer a b _ => 1 + a.nodes + b.nodes
  | .and a b => 1 + a.nodes + b.nodes
  | .or a b => 1 + a.nodes + b.nodes
  | .not a => 1 + a.nodes

def GuardedDensity.Guard.jumps (envB : ℕ) (X U : ℚ) : Guard → ℕ
  | .affine _ _ => 1
  | .integer a b _ => 1 + a.jumps envB X U + b.jumps envB X U
  | .and a b => a.jumps envB X U + b.jumps envB X U
  | .or a b => a.jumps envB X U + b.jumps envB X U
  | .not a => a.jumps envB X U

/-- Node count, with `sum` and `labels` bodies counted once per index. -/
def GExpr.size (envB : ℕ) (X U : ℚ) : GExpr → ℕ
  | .affine _ _ _ => 1
  | .integer a => 1 + a.nodes
  | .add a b => 1 + a.size envB X U + b.size envB X U
  | .scale _ a => 1 + a.size envB X U
  | .indexScale _ a => 1 + a.size envB X U
  | .choose g a b => 1 + g.nodes + a.size envB X U + b.size envB X U
  | .min a b => 1 + a.size envB X U + b.size envB X U
  | .max a b => 1 + a.size envB X U + b.size envB X U
  | .sum lo hi body =>
      1 + (2 * (lo.bound envB X U + hi.bound envB X U) + 1) *
        body.size (Nat.max envB (lo.bound envB X U + hi.bound envB X U)) X U
  | .labels order body =>
      1 + order.length * body.size (Nat.max envB ((order.map Int.natAbs).foldr Nat.max 0)) X U
  | .residue _ => 1

/-- Total floor jumps and guard switches over the compact head, with sums unrolled. -/
def GExpr.jumps (envB : ℕ) (X U : ℚ) : GExpr → ℕ
  | .affine _ _ _ => 0
  | .integer a => a.jumps envB X U
  | .add a b => a.jumps envB X U + b.jumps envB X U
  | .scale _ a => a.jumps envB X U
  | .indexScale _ a => a.jumps envB X U
  | .choose g a b => g.jumps envB X U + a.jumps envB X U + b.jumps envB X U
  | .min a b => a.jumps envB X U + b.jumps envB X U
  | .max a b => a.jumps envB X U + b.jumps envB X U
  | .sum lo hi body =>
      lo.jumps envB X U + hi.jumps envB X U +
        (2 * (lo.bound envB X U + hi.bound envB X U) + 1) *
          body.jumps (Nat.max envB (lo.bound envB X U + hi.bound envB X U)) X U
  | .labels order body =>
      order.length * body.jumps (Nat.max envB ((order.map Int.natAbs).foldr Nat.max 0)) X U
  | .residue a => a.toAffine.jumps envB X U

/-- Seams: floor jumps and guard switches, plus at most size^6 new seams charged to each of at most
size extrema on each of the jumps + 1 intervals (cf-paired SEAM-BOUND.md). -/
def GExpr.seamBound (E : GExpr) (X U : ℚ) : ℕ :=
  E.jumps 0 X U + (E.jumps 0 X U + 1) * (E.size 0 X U) ^ 7   -- cf-paired SEAM-BOUND.md; the square was false (cf-paired [112])

theorem GExpr.compileHead_length (E : GExpr) (X U : ℚ) :
    (E.compileHead X U).length ≤ (E.size 0 X U + 1) * ((E.headSeams X U).length + 1) := by
  simp only [GExpr.compileHead,GExpr.headSeams,GExpr.HeadCompile.Kernel.runs_eq,List.length_map,List.length_drop]
  cases hn : (GExpr.HeadCompile.runs E X U).length with
  | zero => simp
  | succ n =>
      simp only [Nat.succ_sub_one]
      have h : 1 ≤ E.size 0 X U + 1 := Nat.succ_le_succ (Nat.zero_le _)
      simpa only [one_mul] using Nat.mul_le_mul_right (n+1) h

theorem GExpr.HeadCompile.headSeams_strictSorted (E : GExpr) (X U : ℚ) :
    (E.headSeams X U).Pairwise (· < ·) := by
  have h : (GExpr.HeadCompile.runs E X U).Pairwise (fun a b => a.lower < b.lower) := by
    unfold GExpr.HeadCompile.runs
    split
    · rename_i hw
      exact Run.lower_strict _ _ _ (compileAt_partition E [] (1/U) X (one_div_pos.mpr hw.1))
    · simp
  have hd := h.sublist (List.drop_sublist 1 (GExpr.HeadCompile.runs E X U))
  simpa only [GExpr.headSeams,Kernel.runs_eq,List.pairwise_map] using hd

theorem GExpr.HeadCompile.headSeams_nodup (E : GExpr) (X U : ℚ) :
    (E.headSeams X U).Nodup :=
  List.Pairwise.imp (fun h => ne_of_lt h) (headSeams_strictSorted E X U)

theorem GExpr.HeadCompile.floorRuns_length (env : List ℤ) (lo hi : ℚ) (a : Affine) :
    (floorRuns env lo hi a).length ≤
      (GExpr.indices (Min.min ⌊affineQ a env lo⌋ ⌊affineQ a env hi⌋)
        (Max.max ⌊affineQ a env lo⌋ ⌊affineQ a env hi⌋)).length := by
  have h (ks : List ℤ) :
      (ks.flatMap fun k => clipped lo hi
        [a.threshold env k false,negateAtom (a.threshold env (k+1) false)] k).length ≤ ks.length := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      have hk := clipped_length lo hi [a.threshold env k false,negateAtom (a.threshold env (k+1) false)] k
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  unfold floorRuns
  simpa only [List.length_mergeSort] using h _

theorem GExpr.HeadCompile.atomRuns_length (lo hi : ℚ) (g : RootAtom) :
    (atomRuns lo hi g).length ≤ 2 := by
  have ht := clipped_length lo hi [g] true
  have hf := clipped_length lo hi [negateAtom g] false
  unfold atomRuns
  simp only [List.length_mergeSort,List.length_append]
  omega

theorem GExpr.HeadCompile.headSeams_nil_of_bad_window (E : GExpr) (X U : ℚ)
    (hw : ¬(0 < U ∧ 1/U < X)) : E.headSeams X U = [] := by
  simp only [GExpr.headSeams,Kernel.runs_eq,runs,if_neg hw,List.drop_nil,List.map_nil]

theorem GExpr.HeadCompile.affine_headSeams (a b offset : Coeff) (X U : ℚ) :
    (GExpr.affine a b offset).headSeams X U = [] := by
  simp only [GExpr.headSeams,Kernel.runs_eq,runs]
  split
  · simp only [compileAt,single]
    split <;> simp
  · simp

theorem GExpr.HeadCompile.floor_difference_le (a b : ℚ) (M : ℕ)
    (hab : |a-b| ≤ (M : ℚ)) : |⌊a⌋-⌊b⌋| ≤ (M : ℤ)+1 := by
  have haL := Int.floor_le a
  have haR := Int.lt_floor_add_one a
  have hbL := Int.floor_le b
  have hbR := Int.lt_floor_add_one b
  have hab' := abs_le.mp hab
  have hl : -(M : ℤ)-1 ≤ ⌊a⌋-⌊b⌋ := by
    exact_mod_cast (show -(M : ℚ)-1 ≤ ((⌊a⌋ : ℤ) : ℚ)-((⌊b⌋ : ℤ) : ℚ) by
      linarith only [haR,hbL,hab'.1])
  have hu : ⌊a⌋-⌊b⌋ ≤ (M : ℤ)+1 := by
    exact_mod_cast (show ((⌊a⌋ : ℤ) : ℚ)-((⌊b⌋ : ℤ) : ℚ) ≤ (M : ℚ)+1 by
      linarith only [haL,hbR,hab'.2])
  exact abs_le.mpr ⟨by omega,hu⟩

theorem GExpr.HeadCompile.floorRuns_length_of_span (env : List ℤ) (lo hi : ℚ)
    (a : Affine) (C : ℚ) (hspan : |affineQ a env lo-affineQ a env hi| ≤ C) :
    (floorRuns env lo hi a).length ≤ ⌈C⌉₊+2 := by
  have h := floorRuns_length env lo hi a
  have hab := floor_difference_le (affineQ a env lo) (affineQ a env hi) ⌈C⌉₊
    (hspan.trans (Nat.le_ceil C))
  have hh := abs_le.mp hab
  simp only [GExpr.indices,List.length_map,List.length_range] at h
  rcases le_total (⌊affineQ a env lo⌋ : ℤ) ⌊affineQ a env hi⌋ with he | he
  · simp only [min_eq_left he,max_eq_right he] at h
    omega
  · simp only [min_eq_right he,max_eq_left he] at h
    omega

theorem GExpr.HeadCompile.coordinate_abs_le (coord : Coordinate) (X U q : ℚ)
    (hU : 0 < U) (hlo : 1/U ≤ q) (hhi : q ≤ X) :
    |(match coord with | .physical => q | .reciprocal => q⁻¹)| ≤ Max.max X U := by
  have hq : 0 < q := (one_div_pos.mpr hU).trans_le hlo
  cases coord with
  | physical => exact (le_of_eq (abs_of_pos hq)).trans (hhi.trans (le_max_left _ _))
  | reciprocal =>
    have hu : q⁻¹ ≤ U := by
      simpa only [one_div,inv_inv] using inv_anti₀ (one_div_pos.mpr hU) hlo
    exact (le_of_eq (abs_of_pos (inv_pos.mpr hq))).trans (hu.trans (le_max_right _ _))

theorem GExpr.HeadCompile.affine_span_le (a : Affine) (B : ℕ) (env : List ℤ)
    (X U lo hi : ℚ) (hU : 0 < U) (hlo : 1/U ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ X)
    (he : ∀ z ∈ env, |(z : ℝ)| ≤ (B : ℝ)) :
    |affineQ a env lo-affineQ a env hi| ≤ 2*a.slope.bound B*Max.max X U := by
  have hsR := GExpr.HeadBound.coeff_abs_le a.slope B env he
  have hs : |a.slope.eval env| ≤ a.slope.bound B := by
    exact_mod_cast hsR
  have hzlo := coordinate_abs_le a.coord X U lo hU hlo (hlh.trans hhi)
  have hzhi := coordinate_abs_le a.coord X U hi hU (hlo.trans hlh) hhi
  have hz : |(match a.coord with | .physical => lo | .reciprocal => lo⁻¹)-
      (match a.coord with | .physical => hi | .reciprocal => hi⁻¹)| ≤ 2*Max.max X U := by
    cases hc : a.coord <;> simp only [hc] at hzlo hzhi ⊢
    · have ht := abs_sub_le lo 0 hi
      simp only [sub_zero,zero_sub,abs_neg] at ht
      exact ht.trans (by linarith only [hzlo,hzhi])
    · have ht := abs_sub_le lo⁻¹ 0 hi⁻¹
      simp only [sub_zero,zero_sub,abs_neg] at ht
      exact ht.trans (by linarith only [hzlo,hzhi])
  have hfactor : affineQ a env lo-affineQ a env hi = a.slope.eval env*
      ((match a.coord with | .physical => lo | .reciprocal => lo⁻¹)-
       (match a.coord with | .physical => hi | .reciprocal => hi⁻¹)) := by
    cases hc : a.coord <;> simp only [affineQ,hc] <;> ring
  rw [hfactor,abs_mul]
  calc
    _ ≤ a.slope.bound B*(2*Max.max X U) :=
      mul_le_mul hs hz (abs_nonneg _) ((abs_nonneg _).trans hs)
    _ = _ := by ring

theorem GExpr.HeadCompile.floorRuns_length_le_jumps (a : Affine) (B : ℕ) (env : List ℤ)
    (X U lo hi : ℚ) (hU : 0 < U) (hlo : 1/U ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ X)
    (he : ∀ z ∈ env, |(z : ℝ)| ≤ (B : ℝ)) :
    (floorRuns env lo hi a).length ≤ a.jumps B X U+1 := by
  have h := floorRuns_length_of_span env lo hi a _ (affine_span_le a B env X U lo hi hU hlo hlh hhi he)
  simpa only [Affine.jumps,Nat.add_assoc,show 1+1 = 2 from rfl] using h





#print axioms GExpr.HeadCompile.floorRuns_length_le_jumps
#print axioms GExpr.HeadCompile.floorRuns_length_of_span
#print axioms GExpr.HeadCompile.extrema_length
#print axioms GExpr.HeadCompile.headSeams_nodup
#print axioms GExpr.compileHead_length
end CatalanCore.Uniform.Content.Generic.UR
