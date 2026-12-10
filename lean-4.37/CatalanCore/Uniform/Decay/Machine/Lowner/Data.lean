module
public import CatalanCore.Uniform.Decay.Machine.EP
public import CatalanCore.Uniform.Decay.Class.ClassDB1
public import Mathlib.Algebra.Polynomial.CoeffList
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open scoped BigOperators
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Class Filter

/-- Canonical rational presentation, with its actual Bézout coefficients. -/
noncomputable def present (f : RatFun) : RatFunL where
  num := f.num.coeffList.reverse
  den := f.denom.coeffList.reverse
  bezA := (Classical.choose (RatFunc.isCoprime_num_denom f)).coeffList.reverse
  bezB := (Classical.choose (Classical.choose_spec (RatFunc.isCoprime_num_denom f))).coeffList.reverse

/-- Frozen charge of a periodic block collection, with the indicated signed density factor. -/
def frozenBlocks (B : BlockCollection) (w : ℚ) : PiecewiseMeasure :=
  List.ofFn fun j : Fin B.n =>
    { lo := .rational (B.block j).u, hi := .rational (B.block j).v,
      dens := w / (B.block j).d }

/-- Minus the average of the limiting row and column node measures. -/
def frozen (D : ClassDRationalDesign) : PiecewiseMeasure :=
  frozenBlocks D.blocks.common (-1) ++ frozenBlocks D.blocks.row (-1 / 2) ++
    frozenBlocks D.blocks.column (-1 / 2)

noncomputable def blockSecond (B : BlockCollection) (w : ℚ) : RatFun :=
  ∑ j : Fin B.n, algebraMap ℚ RatFun (-2 * w / (B.block j).d) *
    ((RatFunc.X - algebraMap ℚ RatFun (B.block j).u)⁻¹ -
      (RatFunc.X - algebraMap ℚ RatFun (B.block j).v)⁻¹)

/-- The full frozen-charge field on every atom, including probe atoms. -/
noncomputable def atomField (D : ClassDRationalDesign) : EPField where
  VppL := present (blockSecond D.blocks.common (-1) + blockSecond D.blocks.row (-1 / 2) +
    blockSecond D.blocks.column (-1 / 2))
  stripRate := 0
  const := 0
  linear := 0

/-- The physical continuum strip field. The frozen potential is added by EP.gasV. -/
noncomputable def stripField : EPField where
  VppL := present 0
  stripRate := 2
  const := 0
  linear := 0

/-- A mode records the bounded paired deletion, independently of the accuracy level. -/
abbrev Mode (D : ClassDRationalDesign) := Fin (D.depthBound + 1)

def mode (D : ClassDRationalDesign) (i : D.familyOf.ι) : Mode D :=
  ⟨min (D.toClassDDesign.deleted i).card D.depthBound, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Particle count for a deletion mode, at every natural scale. -/
def count (D : ClassDRationalDesign) (m : Mode D) (n : ℕ) : ℕ :=
  (D.blocks.geometry n).rows.card - m.val

noncomputable def countError (D : ClassDRationalDesign) : ℝ :=
  D.blocks.rowConst + D.depthBound

theorem count_error (D : ClassDRationalDesign) (m : Mode D) (n : ℕ) :
    |(count D m n : ℝ) - n * (D.blocks.totalMass : ℝ)| ≤ countError D := by
  have h := D.blocks.card_rows_bound n
  have h' : |((D.blocks.geometry n).rows.card : ℝ) - (D.blocks.totalMass : ℝ) * n| ≤ D.blocks.rowConst := by exact_mod_cast h
  have hm : (m.val : ℝ) ≤ D.depthBound := by exact_mod_cast Nat.le_of_lt_succ m.isLt
  have hsub : ((D.blocks.geometry n).rows.card : ℝ) - m.val ≤ count D m n := by
    have hh : (D.blocks.geometry n).rows.card ≤ count D m n + m.val := by dsimp [count]; omega
    have hh' : ((D.blocks.geometry n).rows.card : ℝ) ≤ count D m n + m.val := by exact_mod_cast hh
    linarith
  have hle : (count D m n : ℝ) ≤ (D.blocks.geometry n).rows.card := by
    exact_mod_cast Nat.sub_le (D.blocks.geometry n).rows.card m.val
  rw [abs_le] at h' ⊢
  dsimp [countError]
  constructor <;> nlinarith

theorem count_eq (D : ClassDRationalDesign) :
    ∀ᶠ n : ℕ in atTop, ∀ i : D.familyOf.ι, D.familyOf.Adm i →
      D.toClassDDesign.nativeScale i = n → count D (mode D i) n = i.2.card + (D.geometry i.1).k := by
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp D.toClassDDesign.depth_le
  filter_upwards [eventually_ge_atTop (D.stride * r₀)] with n hn i hi hs
  have hr : r₀ ≤ i.1 := by
    rw [← hs] at hn
    exact Nat.le_of_mul_le_mul_left hn D.stride_pos
  have hd := (D.toClassDDesign.deleted_card_le i hi).trans (hr₀ i.1 hr)
  have hg : D.blocks.geometry n = D.geometry i.1 := by rw [← hs]; exact (D.geometry_eq i.1).symm
  have hdc : (D.toClassDDesign.deleted i).card = (D.geometry i.1).C.card - i.2.card := by
    rw [ClassDDesign.deleted, Finset.card_sdiff_of_subset (D.toClassDDesign.common_subset i), D.toClassDDesign.card_common]
  have hretain : i.2.card ≤ (D.geometry i.1).C.card := by
    rw [← D.toClassDDesign.card_common]
    exact Finset.card_le_card (D.toClassDDesign.common_subset i)
  simp only [count, mode, Nat.min_eq_left hd, hg]
  rw [CatalanCore.Rect.Geometry.rows, Finset.card_union_of_disjoint (D.geometry i.1).disjCX, hdc]
  change _ = i.2.card + (D.geometry i.1).X'.card
  omega

end CatalanCore.Uniform.Decay.Machine.Lowner

