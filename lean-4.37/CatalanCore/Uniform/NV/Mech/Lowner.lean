module

public import CatalanCore.Uniform.NV.Mech.Period
public import CatalanCore.Uniform.Support.NV

@[expose] public section

namespace CatalanCore.Uniform

open Filter Finset Polynomial
open CatalanCore.Uniform.NVAdapter
open CatalanCore.Uniform.Support

/-- The rational-step Löwner description of the finite-selection argument.
The rational increment and jet data can vary with the step of the size lattice. -/
structure LownerShiftDescription where
  centre : ℝ
  stride : ℕ
  stride_pos : 0 < stride
  shift : ℕ
  shift_pos : 0 < shift
  geometry : NodeFamily
  numerator : ℕ → ℚ[X]
  denominator : ℕ → ℚ[X]
  denominator_degree : ∀ r, 2 ≤ (denominator r).natDegree
  balanced : ∀ r, (numerator r).natDegree ≤ (denominator r).natDegree - 2
  regular : ∀ r a : ℕ, (denominator r).eval (a : ℚ) ≠ 0
  value : ℕ → ℕ → ℚ
  diagonal : ℕ → ℕ → ℚ
  stepData : ∀ (r : ℕ) (x : ℚ), NV.StepData shift (denominator r) (numerator r)
    (NV.onNaturals (value r)) (NV.onNaturals fun a => x - diagonal r a)
  nonsummable : ∀ r, NV.NonsummableStep (shift : ℚ) (denominator r) (numerator r)
  visible : ∀ᶠ r : ℕ in atTop,
    1 ≤ (geometry r).C.card + (geometry r).k ∧
      NV.componentCount ((geometry r).C ∪ (geometry r).X' ∪ (geometry r).Y') shift +
        (denominator r).natDegree ≤ (geometry r).C.card + 3

namespace LownerShiftDescription

/-- The component bound on the number of common nodes that can be deleted. -/
def depth (D : LownerShiftDescription) (r : ℕ) : ℕ :=
  let G := D.geometry r
  ((D.denominator r).natDegree + NV.componentCount (G.C ∪ G.X' ∪ G.Y') D.shift +
    NV.componentCount G.C D.shift - 2) / 2

/-- The actual common complements of the rational-step pencil. -/
noncomputable def familyOf (D : LownerShiftDescription) : PolyFamily where
  const := D.centre
  ι := D.geometry.Index
  deg := fun i => i.2.card
  Adm := fun i => (D.geometry i.1).C.card - i.2.card ≤ D.depth i.1
  Q := fun i => SeqFamily.poly (D.value i.1) (D.diagonal i.1) D.geometry i

def strideStep (D : LownerShiftDescription) (i : D.familyOf.ι) : ℕ := i.1

def nativeScale (D : LownerShiftDescription) (i : D.familyOf.ι) : ℕ := D.stride * D.strideStep i

end LownerShiftDescription

/-- Characteristic-zero finite selection for the balanced nonsummable rational
increment. The selected member is the nonzero full or commonly deleted minor. -/
theorem lowner_hasNV0 (D : LownerShiftDescription) : HasNV0 D.familyOf D.strideStep := by
  obtain ⟨R0, hvisible⟩ := eventually_atTop.mp D.visible
  refine ⟨R0, ?_⟩
  intro r hr x
  let G := D.geometry r
  have hG := hvisible r hr
  obtain ⟨s, hs, hdet⟩ := NV.step_component_nv_of_nonsummable (model G)
    D.shift (D.denominator r).natDegree G.C.card G.k (D.denominator r) (D.numerator r)
    (NV.onNaturals (D.value r)) (NV.onNaturals fun a => x - D.diagonal r a)
    (D.stepData r x) (D.nonsummable r) (D.denominator_degree r) le_rfl (D.balanced r)
    (G.C ∪ G.X' ∪ G.Y') G.C
    (fun a ha => Finset.mem_union_left _ (Finset.mem_union_left _ ha)) rfl
    (full_nodes_card G) (model_union G) (model_inter G) (model_rows_card G) hG.1 hG.2
  obtain ⟨S, hS, hdetS⟩ := seq_retained_of_model_deletion (D.value r) (D.diagonal r) x G s hdet
  refine ⟨⟨r, S⟩, ?_, rfl, ?_⟩
  · change G.C.card - S.card ≤ D.depth r
    rw [hS]
    exact hs
  · change (SeqFamily.poly (D.value r) (D.diagonal r) D.geometry ⟨r, S⟩).eval x ≠ 0
    have hEval := SeqFamily.evalQ_poly (D.value r) (D.diagonal r) D.centre
      D.geometry (D.depth r) ⟨r, S⟩ x
    change (SeqFamily.poly (D.value r) (D.diagonal r) D.geometry ⟨r, S⟩).eval x = _ at hEval
    rw [hEval]
    exact hdetS

/-- The same member selection indexed by the native rank of the construction. -/
theorem lowner_nvWindow (D : LownerShiftDescription) {μ a b : ℝ}
    (ha : 0 < a) (hab : a < b) : NVWindow D.familyOf D.nativeScale μ a b :=
  nvWindow_of_nv0_period D.stride_pos (fun _ _ => rfl) (lowner_hasNV0 D) ha hab

#print axioms lowner_hasNV0
#print axioms lowner_nvWindow

end CatalanCore.Uniform
