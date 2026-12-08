module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.PieceCover
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Quotient
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Regular
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Set

/-- The DCT bound only needs per-piece estimates on the integration interval. -/
theorem PeriodPartition.uniform_bound_on_open {T : Type*}
    (test : PieceCertificate → Bool) (ps : List PieceCertificate)
    (F : T → ℝ → ℂ) (bound : PieceCertificate → ℝ) (hc : PeriodPartition.check test 0 ps=true)
    (hb : ∀ p∈ps,test p=true → ∀ x t,t∈Ioo (0:ℝ) 1 →
      t∈Icc (p.a:ℝ) ((p.a+p.h:ℚ):ℝ) → ‖F x t‖ ≤ bound p) :
    ∀ x t,t∈Ioo (0:ℝ) 1 → ‖F x t‖ ≤ ∑ i : Fin ps.length,|bound (ps.get i)| := by
  intro x t ht
  obtain ⟨p,hp,hcheck,hpt⟩ := PeriodPartition.covers test ps 0 hc (by
    simpa only [Rat.cast_zero] using (show t∈Ico (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩))
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
  calc
    ‖F x t‖ ≤ bound p := hb p hp hcheck x t ht hpt
    _ ≤ |bound p| := le_abs_self _
    _ = |bound (ps.get i)| := by rw [hi]
    _ ≤ ∑ j : Fin ps.length,|bound (ps.get j)| :=
      Finset.single_le_sum (f := fun j => |bound (ps.get j)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- C72: the packed per-piece residual theorem, taken as a hypothesis until its
implementation lands, plus the checked partition gives a uniform dominator. -/
theorem residual_partition_dominated {T : Type*} (I : T → IntegralData)
    (ps : List PieceCertificate) (test : PieceCertificate → Bool)
    (V : PieceCertificate → ℝ → ℂ) (C : PieceCertificate → ℝ)
    (hc : PeriodPartition.check test 0 ps=true) (hreg : ∀ x,(I x).Regular)
    (hpiece : ∀ p∈ps,test p=true → (p.delta:ℝ)<1 ∧
      ∀ x t,t∈Icc (p.a:ℝ) ((p.a+p.h:ℚ):ℝ) →
        ‖1-(V p t)^2*((I x).denominator t)^2*(I x).radicand t‖ ≤ (p.delta:ℝ) ∧
        ‖(I x).numerator t*V p t‖ ≤ C p) :
    ∃ M : ℝ,∀ x t,t∈Ioo (0:ℝ) 1 →
      ‖(I x).numerator t/((I x).denominator t*(I x).radical t)‖ ≤ M := by
  refine ⟨∑ i : Fin ps.length,|C (ps.get i)/(1-((ps.get i).delta:ℝ))|,?_⟩
  apply PeriodPartition.uniform_bound_on_open test ps _ (fun p => C p/(1-(p.delta:ℝ))) hc
  intro p hp ht x t hinner hpt
  have hs := hpiece p hp ht
  have hb := hs.2 x t hpt
  exact Packed.radicand_quotient_bound _ _ _ _ _ _ _ hs.1
    ((hreg x).square t ⟨hinner.1.le,hinner.2.le⟩) hb.1 hb.2

#print axioms PeriodPartition.uniform_bound_on_open
#print axioms residual_partition_dominated
end CatalanCore.Uniform.Decay.Machine.Direct
