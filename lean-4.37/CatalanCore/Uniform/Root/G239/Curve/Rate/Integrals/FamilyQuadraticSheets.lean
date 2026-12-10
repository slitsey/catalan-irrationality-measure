module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticSheetContinuity
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticPhysicalPath
public import CatalanCore.Uniform.Root.G239.Curve.Loop.BoundaryPolynomial
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set Complex Filter Topology
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem family_node_quotient_continuous (t : NodeParameter) (k : Fin 4) :
    ContinuousOn (nodeSheetQuotient ((familyPrepared t).y k) (-2) (1/2) (familyData t).w)
      (Icc (0 : ℝ) 1) := by
  have hop : IsOpen {z : ℂ | 0<z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hw : 0<(familyData t).w.im := by linarith [familyData_im t]
  have hd := ((familyPrepared t).sheets.y_holo k).differentiableAt (hop.mem_nhds hw)
  exact nodeSheetQuotient_continuous _ _ _ _ (family_quadratic_sheet_continuous t k)
    (nodePath_comp_hasDerivAt _ (-2) (1/2) _ _ hd.hasDerivAt).differentiableAt

theorem family_quadratic_active_reconstruct (t : NodeParameter) (k : Fin 4)
    (hk : k=0 ∨ k=3) (s : ℝ) :
    (familyPrepared t).y k (nodePath (-2) (1/2) (familyData t).w s) =
      (familyData t).yw+((s-1/2 : ℝ) : ℂ)*
        nodeSheetQuotient ((familyPrepared t).y k) (-2) (1/2) (familyData t).w s := by
  have hn := (familyPrepared t).sheets.node
  rw [familyPrepared_data] at hn
  have hv : (familyPrepared t).y k (familyData t).w=(familyData t).yw := by
    rcases hk with rfl | rfl
    · exact hn.1
    · exact hn.2
  simpa only [hv] using nodeSheetQuotient_reconstruct ((familyPrepared t).y k) (-2) (1/2) (familyData t).w s

theorem family_quadratic_sheet_root (t : NodeParameter) (k : Fin 4) (s : ℝ)
    (hs : s∈Icc (0 : ℝ) 1) :
    (familyData t).G ((familyPrepared t).y k (nodePath (-2) (1/2) (familyData t).w s))
      (nodePath (-2) (1/2) (familyData t).w s)=0 := by
  by_cases h0 : s=0
  · subst s
    rw [nodePath_zero]
    have ha := family_left_anchor t
    rw [←familyPrepared_ends_endpoint t] at ha
    have hh := (familyPrepared t).sheets.quartic_real 1 ha (by norm_num) k
    rw [familyPrepared_data] at hh
    exact hh
  by_cases h1 : s=1
  · subst s
    rw [nodePath_one]
    have ha := family_positive_endpoint t
    rw [←familyPrepared_ends_endpoint t] at ha
    have hh := (familyPrepared t).sheets.quartic_real 4 ha (by norm_num) k
    rw [familyPrepared_data] at hh
    exact hh
  have hi := nodePath_upper (-2) (1/2) (by linarith [familyData_im t])
    ⟨lt_of_le_of_ne hs.1 (Ne.symm h0),lt_of_le_of_ne hs.2 h1⟩
  have hh := (familyPrepared t).sheets.quartic k _ hi
  rw [familyPrepared_data] at hh
  exact hh

#print axioms family_node_quotient_continuous
#print axioms family_quadratic_sheet_root
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
