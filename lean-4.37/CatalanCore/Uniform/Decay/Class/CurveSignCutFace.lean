module

public import CatalanCore.Uniform.Decay.Class.CurveSignCutCrossing
public import CatalanCore.Uniform.Decay.Class.CurveSignCutMaximum
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Set

/-- The open complement of the zero level within the normalized bank. -/
def SolvedMarkedCurve.nonzeroRegion {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) : Set X :=
  {x ∈ curve.interior | curve.u x ≠ 0}

theorem SolvedMarkedCurve.isOpen_nonzeroRegion {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) : IsOpen curve.nonzeroRegion := by
  have hopen : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
  exact curve.continuous_interior.isOpen_inter_preimage curve.isOpen_interior hopen

/-- A locally constant coefficient on the level complement, with support
contained in a compact part of the interior, vanishes everywhere. -/
theorem SolvedMarkedCurve.compact_face_coefficient_eq_zero {X : Type*}
    [TopologicalSpace X] [T2Space X] (curve : SolvedMarkedCurve X) {K : Set X}
    (compact : IsCompact K) (contained : K ⊆ curve.interior)
    (value : curve.nonzeroRegion → ℝ) (constant : IsLocallyConstant value)
    (supported : ∀ x, value x ≠ 0 → x.val ∈ K) :
    ∀ x, value x = 0 := by
  intro x
  by_contra nonzero
  let fiber : Set curve.nonzeroRegion := {z | value z = value x}
  let face : Set X := Subtype.val '' fiber
  have fiberClopen : IsClopen fiber := constant.isClopen_fiber _
  have faceOpen : IsOpen face := curve.isOpen_nonzeroRegion.isOpenMap_subtypeVal _ fiberClopen.2
  have faceSubset : face ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    exact supported z (fun h => nonzero (hz.symm.trans h))
  have closureSubset : closure face ⊆ K := closure_minimal faceSubset compact.isClosed
  have faceCompact : IsCompact (closure face) := compact.of_isClosed_subset isClosed_closure closureSubset
  have boundary : EqOn curve.u (fun _ => 0) (frontier face) := by
    intro y hy
    have hy' : y ∈ closure face ∧ y ∉ face := by
      simpa only [frontier, faceOpen.interior_eq, mem_sdiff] using hy
    by_contra hyNonzero
    have hyRegion : y ∈ curve.nonzeroRegion := ⟨contained (closureSubset hy'.1), hyNonzero⟩
    have hyClosure : (⟨y, hyRegion⟩ : curve.nonzeroRegion) ∈ closure fiber := by
      rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      exact hy'.1
    have hyFiber : (⟨y, hyRegion⟩ : curve.nonzeroRegion) ∈ fiber := by
      rw [← fiberClopen.1.closure_eq]
      exact hyClosure
    exact hy'.2 ⟨⟨y, hyRegion⟩, hyFiber, rfl⟩
  have hxFace : x.val ∈ face := ⟨x, rfl, rfl⟩
  exact x.property.2
    (curve.eqOn_zero_of_compact_frontier faceOpen faceCompact (closureSubset.trans contained)
      boundary hxFace)

/-- If each zero-crossing circulation admits a compactly supported face
coefficient with its oriented edge jumps, the cut crossing map is injective. -/
theorem crossingMap_injective_of_compact_face_coefficients
    {X V : Type*} [TopologicalSpace X] [T2Space X] [DecidableEq V]
    (curve : SolvedMarkedCurve X) {G : SimpleGraph V} [Fintype G.edgeSet]
    (orientation : GraphOrientation G) {h n : ℕ}
    (crossings : SignedCutCrossings G.edgeSet h n)
    (face : ∀ c : orientation.Circulation, crossingMap orientation crossings c = 0 →
      ∃ (K : Set X) (value : curve.nonzeroRegion → ℝ),
        IsCompact K ∧ K ⊆ curve.interior ∧ IsLocallyConstant value ∧
        (∀ x, value x ≠ 0 → x.val ∈ K) ∧
        ∀ e : G.edgeSet, ∃ left right, value left - value right = c.val e) :
    Function.Injective (crossingMap orientation crossings) := by
  intro c d heq
  have zeroCross : crossingMap orientation crossings (c - d) = 0 := by
    rw [map_sub, heq, sub_self]
  obtain ⟨K, value, compact, contained, constant, supported, jumps⟩ :=
    face (c - d) zeroCross
  have vanish := curve.compact_face_coefficient_eq_zero compact contained value constant supported
  apply sub_eq_zero.mp
  apply Subtype.ext
  funext e
  obtain ⟨left, right, jump⟩ := jumps e
  rw [vanish left, vanish right, sub_self] at jump
  exact jump.symm

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.SolvedMarkedCurve.compact_face_coefficient_eq_zero
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.crossingMap_injective_of_compact_face_coefficients

