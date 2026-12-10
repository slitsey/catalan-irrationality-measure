module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.ActiveNodeInputs
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightActiveLabels
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightJointFacts
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticPrepareFacts
public import CatalanCore.Uniform.Root.G239.Curve.Loop.SemanticInputs
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootChecks
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set Complex Filter Topology
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem family_active_node_labels (t : NodeParameter) :
    ‖nodeSheetQuotient ((familyPrepared t).y 0) (-2) (1/2) (familyData t).w (1/2)-
      inputFunction heightZeroU (1/2)‖<1/100 ∧
    ‖nodeSheetQuotient ((familyPrepared t).y 3) (-2) (1/2) (familyData t).w (1/2)-
      inputFunction heightThreeU (1/2)‖<1/100 := by
  obtain ⟨u0,u3,hu0,hu3,hclose,he⟩ := family_sheet_enclosures t
  have hop : IsOpen {z : ℂ | 0<z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hw : 0<(familyData t).w.im := by linarith [familyData_im t]
  have hd (k : Fin 4) := ((familyPrepared t).sheets.y_holo k).differentiableAt (hop.mem_nhds hw)
  have hnhd : Icc (0 : ℝ) 1 ∈ nhds (1/2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hnode := (familyPrepared t).sheets.node
  rw [familyPrepared_data] at hnode
  have h0valid := (rootCheck_valid zeroRoot_checked).1
  have h3valid := (rootCheck_valid threeRoot_checked).1
  have hnew0 := quadraticRootPrepare_facts height_joint_facts.1
  have hnew3 := quadraticRootPrepare_facts height_joint_facts.2.2.1
  constructor
  · apply active_quadratic_node_label ((familyPrepared t).y 0) u0 (familyData t).w _
      (hd 0).hasDerivAt (hu0.continuousAt hnhd)
      (fun s hs => by rw [hnode.1]; exact (he s hs).1)
      unitU heightZeroU h0valid hnew0.1 rfl rfl
      (by simpa only [CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.zeroApprox] using (hclose (1/2) (by norm_num)).1)
      heightZeroLabel_checked
  · apply active_quadratic_node_label ((familyPrepared t).y 3) u3 (familyData t).w _
      (hd 3).hasDerivAt (hu3.continuousAt hnhd)
      (fun s hs => by rw [hnode.2]; exact (he s hs).2)
      threeU heightThreeU h3valid hnew3.1 rfl rfl
      (by simpa only [CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239.threeApprox] using (hclose (1/2) (by norm_num)).2.2)
      heightThreeLabel_checked

#print axioms family_active_node_labels
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
