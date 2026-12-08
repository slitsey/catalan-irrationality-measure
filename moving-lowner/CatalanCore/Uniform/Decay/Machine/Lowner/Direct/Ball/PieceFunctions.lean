module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.PieceCheck
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Function
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PieceProof
open Set MeasureTheory
noncomputable def vFunction (p : Kernel.Piece) := Packed.kernelFunction p.v p.a p.h
noncomputable def gFunction (p : Kernel.Piece) (t : ℝ) :=
  ((kvFactors p).map (fun q=>Packed.kernelFunction q p.a p.h t)).prod

theorem gFunction_continuous (p : Kernel.Piece) : Continuous (gFunction p) := by
  unfold gFunction
  induction kvFactors p with
  | nil => simpa only [List.map_nil,List.prod_nil] using (continuous_const : Continuous (fun _ : ℝ=>(1:ℂ)))
  | cons q qs ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (Packed.kernelFunction_continuous q p.a p.h).mul ih

theorem list_coordinate (ps : List Kernel.Poly) (hv : ps.all Kernel.Poly.valid=true)
    (a h : ℚ) (hh : h≠0) (t : ℝ) (u : ℂ) (hu : ‖u‖=1)
    (he : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4) :
    Packed.kernelListValue ps u=(ps.map (fun q=>Packed.kernelFunction q a h t)).prod := by
  unfold Packed.kernelListValue
  congr 1
  apply List.map_congr_left
  intro q hq
  exact Packed.kernelFunction_coordinate q (List.all_eq_true.mp hv q hq) a h hh t u hu he


end CatalanCore.Uniform.Decay.Machine.Direct.PieceProof
