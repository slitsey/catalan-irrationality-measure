module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.DirectionalBoxes
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.DirectionalDifferential
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Evaluate

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.SolveAux
open Lowner.Integrals.Coefficients CatalanCore.Uniform.Decay.CurveSign MeasureTheory Set

namespace DirectionBoxData

def sample (d : DirectionBoxData) (M : ℚ × ℚ) (K : ℚ) (p : Params) : Option RatInterval :=
  (SolveAux.sample (descriptor d.layout M K) (fun k => (d.intervals k).lo)
    (fun k => (d.intervals k).hi) p).map (fun I => I.scale K)

theorem sample_sound {d : DirectionBoxData} {L : Layout} (he : d.layout=L)
    (M : ℚ × ℚ) (K : ℚ) (p : Params) {I : RatInterval} (h : d.sample M K p=some I)
    (x : Fin L.parameterCount → ℝ) (y : ℝ → ℂ)
    (hx : ∀k : Fin d.layout.parameterCount,(d.intervals k).Contains (x ⟨k.val,by simpa only [← he] using k.isLt⟩))
    (hy : (descriptor L M K).IsBranch x y) (hb : (descriptor L M K).Bounded x y) :
    I.Contains ((K : ℝ)*(∫ t in Ioo (0 : ℝ) 1,(descriptor L M K).integrand x y t).re) := by
  subst L
  cases hs : SolveAux.sample (descriptor d.layout M K) (fun k => (d.intervals k).lo)
      (fun k => (d.intervals k).hi) p with
  | none => simp only [sample,hs,Option.map_none,reduceCtorEq] at h
  | some J =>
    simp only [sample,hs,Option.map_some,Option.some.injEq] at h
    subst I
    exact RatInterval.contains_scale (SolveAux.sample_sound _ _ _ p hs hx hy hb) K
end DirectionBoxData

namespace CoefficientSlot

def sampleDirectionData {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) (j : Fin n) (p : Params) : Option RatInterval :=
  (S.directionBoxData lo hi j).sample S.normalizer (S.directionalAmplitude j) p

theorem sampleDirectionData_sound {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ)
    (j : Fin n) (p : Params) {I : RatInterval} (h : S.sampleDirectionData lo hi j p=some I)
    {x : Fin n → ℝ} (hx : InBox lo hi x) (y : ℝ → ℂ)
    (hy : S.descriptor.IsBranch (S.map x) y)
    (hb : (S.directional j).descriptor.Bounded ((S.directional j).map x) y) :
    I.Contains (((S.directional j).amplitude : ℝ)*
      (∫ t in Ioo (0 : ℝ) 1,(S.directional j).descriptor.integrand ((S.directional j).map x) y t).re) := by
  have hd := S.directionBoxData_encloses lo hi hx j
  exact DirectionBoxData.sample_sound (DirectionBoxData.layout_eq hd) S.normalizer (S.directionalAmplitude j) p h
    ((S.directional j).map x) y (DirectionBoxData.intervals_contains hd) (S.directional_isBranch j hy) hb
end CoefficientSlot
#print axioms CoefficientSlot.sampleDirectionData_sound
end CatalanCore.Uniform.Decay.Machine.SolveAux
