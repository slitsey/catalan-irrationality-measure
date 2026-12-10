module

public import CatalanCore.Uniform.Decay.Class.CurveSignRealCharacteristic
public import CatalanCore.Uniform.Decay.Class.CurveSignRealSturm

@[expose] public section

namespace CatalanCore.Uniform.Decay.CurveSign

open Polynomial Set
open scoped Function

/-- The signed bank can be read directly from an exact ambient count and
singleton counts on disjoint isolating sets. The counts can be supplied by the
sparse Sturm checker. Enclosures bind the actual unique root in each set. -/
theorem realTrace_of_checked_candidate_boxes
    {n m k : ℕ} {S : CandidateSystem n m} {cert : CandidateIdentityCert S}
    (checked : candidateCheck S cert = true) (θ : Fin n → ℝ)
    {u g : ℝ → ℝ} {a b left right : EReal} (ordered : a < b)
    (derivative : ∀ x ∈ realOpenInterval a b, HasDerivAt u (g x) x)
    (continuous : ContinuousOn g (realOpenInterval a b))
    (leftLimit : realTraceLimit u a b a left) (rightLimit : realTraceLimit u a b b right)
    (nonzero : cert.eliminantAt θ ≠ 0)
    (branch : ∀ x ∈ realOpenInterval a b, g x = 0 → ∃ y, S.Holds θ x y)
    (box : Fin k → Set ℝ)
    (inside : ∀ i, box i ⊆ realOpenInterval a b)
    (disjoint : Pairwise (Disjoint on box))
    (onePerBox : ∀ i, (realRootsIn (cert.eliminantAt θ) (box i)).card = 1)
    (ambientCount : (realRootsIn (cert.eliminantAt θ) (realOpenInterval a b)).card = k)
    {enclosures : Fin k → Option RatInterval}
    (pointCheck : candidatePointCheck enclosures = true)
    (binding : ∀ i x, x ∈ box i → (cert.eliminantAt θ).eval x = 0 →
      match enclosures i with
      | none => x ∉ realOpenInterval a b
      | some I => I.Contains (g x)) :
    RealTraceReading u a b left right := by
  classical
  obtain ⟨root, _, location, enumeration⟩ := realRootsIn_eq_of_singleton_counts
    nonzero box inside disjoint onePerBox ambientCount
  have rootLocation (i : Fin k) : root i ∈ box i ∧ (cert.eliminantAt θ).eval (root i) = 0 :=
    (location i (root i)).mpr rfl
  have rootBinding (i : Fin k) : match enclosures i with
      | none => root i ∉ realOpenInterval a b
      | some I => I.Contains (g (root i)) :=
    binding i (root i) (rootLocation i).1 (rootLocation i).2
  apply realTrace_of_candidate_identity checked θ ordered derivative continuous leftLimit rightLimit
    nonzero branch
  intro x hx
  rw [enumeration] at hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact candidatePointCheck_sound pointCheck root g _ rootBinding i (inside i (rootLocation i).1)

end CatalanCore.Uniform.Decay.CurveSign

#print axioms CatalanCore.Uniform.Decay.CurveSign.realTrace_of_checked_candidate_boxes

