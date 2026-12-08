module
public import CatalanCore.Uniform.Decay.Machine.Lowner.HelperSitesMem
public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.Metadata
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise

theorem interior_helper_left (D : ClassDRationalDesign) (r : ℕ) (x : ℝ) (q : (GroupedResidueLabel D))
    (hq : InteriorLabel D r x q) : (helperPoint D x q).re ≤ -1 := by
  have hbuf : (5 : ℝ) ≤ roundingBuffer D q.1.val := by
    have hh := Nat.le_ceil (|(D.pole q.1.val).headError|+5)
    dsimp [roundingBuffer]
    linarith [abs_nonneg (D.pole q.1.val).headError]
  have hk : roundingBuffer D q.1.val ≤ q.2.1 := le_trans (Nat.le_add_left _ _) hq.1
  have hkR : (roundingBuffer D q.1.val : ℝ) ≤ q.2.1 := by exact_mod_cast hk
  have hh := (abs_le.mp (helper_index_error D x q)).2
  have hre : (helperPoint D x q).re = (helperCoordinate D x q : ℝ) := by
    simp [helperPoint]
  rw [hre]
  linarith

theorem interior_helper_probe_zero (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ)
    {n : ℕ} (hn : 0<n) (r : ℕ) (q : (GroupedResidueLabel D))
    (hq : InteriorLabel D r ((n : ℝ)*x) q) :
    (ep D).probeInd 0 (configSite D γ x n (Sum.inr q))=0 := by
  apply helper_probe_zero D γ x n hn q
  change ¬(-1 < (helperPoint D ((n : ℝ)*x) q).re)
  exact not_lt.mpr (interior_helper_left D r ((n : ℝ)*x) q hq)

theorem configSite_helper_eq (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ)
    (n : ℕ) (q : (GroupedResidueLabel D)) :
    configSite D γ x n (Sum.inr q) = helperSite D x n q := by
  apply Prod.ext
  · exact (helperSite_point D x n q).symm
  · rfl

theorem interior_configSite_mem (D : ClassDRationalDesign) (γ : ℝ → ℂ) (r : ℕ)
    {x : ℝ} (hx : x<0) {n : ℕ} (hn : 0<n) (hscale : D.stride*r=n)
    (q : (GroupedResidueLabel D)) (hq : InteriorLabel D r ((n : ℝ)*x) q) :
    configSite D γ x n (Sum.inr q) ∈ (ep D).sites (resolve D x) n 0 := by
  rw [configSite_helper_eq]
  exact helperSite_mem D r hx hn hscale q hq 0

end CatalanCore.Uniform.Decay.Machine.Lowner
