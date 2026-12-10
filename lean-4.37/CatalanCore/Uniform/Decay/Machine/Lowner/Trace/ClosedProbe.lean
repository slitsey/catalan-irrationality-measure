module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Conclusions
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.LevelArc.Clocked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.LevelArc.HeightPair
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbeDensity
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
open CatalanCore.Uniform.Decay.Machine.Lowner.Simple

 theorem density_nonnegative_parameters (p : Parameters) {j : ℝ} (hj : j < -(p.g:ℝ)) (t : ℝ) :
    0≤density (p.g:ℝ) (p.e:ℝ) j t :=
  density_nonnegative (g_positive p) (e_gt_one p) hj t

#print axioms density_nonnegative_parameters
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
