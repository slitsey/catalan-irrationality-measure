module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryBranch
public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal
public import CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanks
public import CatalanCore.Uniform.Root.G239.Curve.QuarticDegree
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open AlgebraicData

theorem family_geometry_regular (t : NodeParameter) :
    QuarticRegular (familyData t) (geometryEnds t) := by
  have hl := family_local_geometry t
  have hb := family_branch_geometry t
  have hc := family_counts_ranks t
  refine {
    admissible := CatalanCore.GNV.g239_admissible
    n_pos := by decide
    positive_parameters := by decide
    nodes := familyData_nodes t
    w_im := by linarith [familyData_im t]
    ca_between := ?_
    degree := (familyData t).GPolynomial_degree
    branch_locus := hb.branch_locus
    simple_ends := hb.simple_ends
    real_ordinary := hl.real_ordinary
    unique_real_node := fun r hr _ => familyData_unique_real_node t r hr
    node_pairing := family_node_pairing t
    complex_ordinary := hl.complex_ordinary
    local_zero := hl.local_zero
    local_one := hl.local_one
    local_minus_one := hl.local_minus_one
    regular_minus_one := hl.regular_minus_one
    local_infinity := hl.local_infinity
    real_root_counts := hc.real_root_counts
    rank_uL := hc.rank_uL
    rank_cb := hc.rank_cb
    rank_m₂ := hc.rank_m₂ }
  obtain ⟨hca0,hca1⟩ := familyData_ca_bounds t
  have h2 := branchRoot_bracket t 2
  have h3 := branchRoot_bracket t 3
  norm_num [familyBranchLower,familyBranchUpper] at h2 h3
  change branchRoot t 2 < (familyData t).ca ∧ (familyData t).ca < branchRoot t 3
  constructor <;> linarith
#print axioms family_geometry_regular
end CatalanCore.Uniform.Root.G239.Curve
