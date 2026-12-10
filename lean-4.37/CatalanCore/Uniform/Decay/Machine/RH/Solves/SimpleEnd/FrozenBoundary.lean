module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrozenUpperLens
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FreeLens
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem firstCorrection_inverse (P : Parameters) (k : Fin 6) (j : ℕ) (χ : ℂ) (o : Offset P) (z : ℂ) :
    (firstCorrection P k j χ o z)⁻¹ =
      1+Matrix.single 1 0 (Beta.z₂ z^(2*(Beta.tuple P j o).g)*firstCoupling k χ) := by
  rw [firstCorrection,Seams.elementary_inverse 1 0 (by norm_num),
    Seams.elementary_inverse 1 0 (by norm_num),neg_neg]

theorem frozenUpperLens_explicit (P : Parameters) (k : Fin 6) (j : ℕ) (t χ : ℂ) (o : Offset P) (z : ℂ) :
    frozenUpperLens P k j t χ o z =
      (1+Matrix.single 1 0 (Beta.z₂ z^(2*(Beta.tuple P j o).g)*firstCoupling k χ))*
      (1+Matrix.single (activeFirst k) (activeSecond k)
        (if k = 1 then 0 else -(rawOpeningWeight P k j t o z)⁻¹)) := by
  rw [frozenUpperLens,firstCorrection_inverse,frozenLowerBand,Seams.elementary_inverse]
  · by_cases hk : k = 1 <;> simp [hk]
  · fin_cases k <;> norm_num [activeFirst,activeSecond]

set_option maxHeartbeats 1000000 in
theorem frozenLens_boundary {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (k : Fin 6) (j : ℕ) (t χ : ℂ) (o : Offset P) {x : ℝ}
    (hband : x ∈ C.interval (bandInterval k)) (hfirst : firstLensRegion D k x) :
    frozenUpperLens P k j t χ o x = Seams.lensSide P D j t χ o (bandInterval k) true x ∧
      frozenLowerLens P k j t χ o x = Seams.lensSide P D j t χ o (bandInterval k) false x := by
  classical
  have hn {U : Set ℂ} (h : (x : ℂ) ∉ closure U) : (x : ℂ) ∉ U := fun hh => h (subset_closure hh)
  fin_cases k
  · have hl : (x : ℂ) ∈ D.left := hfirst.1
    have hr := hn hfirst.2
    constructor <;> simp [frozenUpperLens_explicit,frozenLowerLens,frozenLowerFirst,frozenLowerBand,
      reflectedScalar,Seams.lensSide,firstCoupling,activeFirst,activeSecond,bandInterval,rawOpeningWeight,hl,hr]
  · change frozenUpperLens P 1 j t χ o x = Seams.lensSide P D j t χ o 3 true x ∧
      frozenLowerLens P 1 j t χ o x = Seams.lensSide P D j t χ o 3 false x
    rw [Seams.lensSide_free_gap C D hD j t χ o 3 (Or.inl rfl) hband true,
      Seams.lensSide_free_gap C D hD j t χ o 3 (Or.inl rfl) hband false]
    constructor <;> simp [frozenUpperLens_explicit,frozenLowerLens,frozenLowerFirst,frozenLowerBand,firstCoupling]
  · have hl := hn hfirst.1
    have hr := hn hfirst.2
    constructor <;> simp [frozenUpperLens_explicit,frozenLowerLens,frozenLowerFirst,frozenLowerBand,
      reflectedScalar,Seams.lensSide,firstCoupling,activeFirst,activeSecond,bandInterval,rawOpeningWeight,Seams.columnProduct,hl,hr]
  · have hl := hn hfirst.1
    have hr := hn hfirst.2
    constructor <;> simp [frozenUpperLens_explicit,frozenLowerLens,frozenLowerFirst,frozenLowerBand,
      reflectedScalar,Seams.lensSide,firstCoupling,activeFirst,activeSecond,bandInterval,rawOpeningWeight,Seams.columnProduct,hl,hr]
  · have hr : (x : ℂ) ∈ D.right := hfirst.1
    have hl := hn hfirst.2
    constructor <;> simp [frozenUpperLens_explicit,frozenLowerLens,frozenLowerFirst,frozenLowerBand,
      reflectedScalar,Seams.lensSide,firstCoupling,activeFirst,activeSecond,bandInterval,rawOpeningWeight,hl,hr]
  · have hr : (x : ℂ) ∈ D.right := hfirst.1
    have hl := hn hfirst.2
    constructor <;> simp [frozenUpperLens_explicit,frozenLowerLens,frozenLowerFirst,frozenLowerBand,
      reflectedScalar,Seams.lensSide,firstCoupling,activeFirst,activeSecond,bandInterval,rawOpeningWeight,hl,hr]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
