module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealChain
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CauchyAlgebra
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Nodes
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Decay.Machine.Lowner
open scoped ComplexConjugate

noncomputable def chainPieces {n : ℕ} (x : Fin (n+1) → ℝ) (d : Fin n → ℝ) : List Piece :=
  List.ofFn (fun i => ⟨max (d i) 0,x i.castSucc,x i.succ⟩)

theorem chainPieces_valid {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x) (d : Fin n → ℝ) :
    ∀ p ∈ chainPieces x d, 0 ≤ p.w ∧ p.lo ≤ p.hi := by
  rw [chainPieces,List.forall_mem_ofFn_iff]
  intro i
  exact ⟨le_max_right _ _,(hx i.castSucc_lt_succ).le⟩

theorem chainPieces_cauchy {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x) (d : Fin n → ℝ) (z : ℂ)
    (hi : ∀ p ∈ chainPieces x d, Integrable (fun s : ℂ => (z-s)⁻¹) (intervalPieceMeasure p)) :
    cauchyTransform (pieceMeasure (chainPieces x d)) z =
      ∑ i : Fin n, max (d i) 0 • (∫ t in x i.castSucc..x i.succ, (z-(t : ℂ))⁻¹) := by
  rw [pieceMeasure_cauchy _ _ (chainPieces_valid x hx d) hi]
  simp only [chainPieces,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem realChain_transform_signed_pieces {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (d : Fin n → ℝ) (z : ℂ)
    (hp : ∀ p ∈ chainPieces x d, Integrable (fun s : ℂ => (z-s)⁻¹) (intervalPieceMeasure p))
    (hm : ∀ p ∈ chainPieces x (fun i => -d i), Integrable (fun s : ℂ => (z-s)⁻¹) (intervalPieceMeasure p)) :
    (realChainSystem x hx d).T z = cauchyTransform (pieceMeasure (chainPieces x d)) z -
      cauchyTransform (pieceMeasure (chainPieces x (fun i => -d i))) z := by
  rw [realChainSystem_transform,chainPieces_cauchy x hx d z hp,chainPieces_cauchy x hx (fun i => -d i) z hm,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← sub_smul]
  congr 1
  by_cases h : 0 ≤ d i
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  · have h' := le_of_not_ge h
    rw [max_eq_right h',max_eq_left (neg_nonneg.mpr h')]; ring

theorem pieceMeasure_symmetric (ps : List Piece) : (pieceMeasure ps).map conj = pieceMeasure ps := by
  calc
    (pieceMeasure ps).map conj = (pieceMeasure ps).map id := Measure.map_congr ((SolvesAux.list_piece_real ps).mono (fun z hz => by
      apply Complex.ext <;> simp [hz]))
    _ = pieceMeasure ps := Measure.map_id

theorem intervalPiece_ae_mem {p : Piece} {K : Set ℂ} (hK : MeasurableSet K)
    (hp : ∀ t ∈ Ioc p.lo p.hi, (t : ℂ) ∈ K) : ∀ᵐ z ∂intervalPieceMeasure p, z ∈ K := by
  unfold intervalPieceMeasure
  apply Measure.ae_smul_measure
  exact (ae_map_iff Complex.continuous_ofReal.measurable.aemeasurable hK).mpr
    ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => hp t ht))

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.realChain_transform_signed_pieces
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.pieceMeasure_symmetric
