module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Certificate
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Set
namespace PeriodPartition

def check (test : PieceCertificate → Bool) : ℚ → List PieceCertificate → Bool
  | cursor,[] => decide (cursor=1)
  | cursor,p::ps => decide (p.a=cursor ∧ 0<p.h) && test p && check test (cursor+p.h) ps

theorem covers (test : PieceCertificate → Bool) (ps : List PieceCertificate) (cursor : ℚ)
    (hc : check test cursor ps=true) {t : ℝ} (ht : t∈Ico (cursor:ℝ) 1) :
    ∃ p∈ps,test p=true ∧ t∈Icc (p.a:ℝ) ((p.a+p.h:ℚ):ℝ) := by
  induction ps generalizing cursor with
  | nil =>
    have he : cursor=1 := of_decide_eq_true hc
    subst cursor
    simp only [Rat.cast_one] at ht
    exact False.elim ((not_lt_of_ge ht.1) ht.2)
  | cons p ps ih =>
    have hh : (p.a=cursor ∧ 0<p.h) ∧ test p=true ∧ check test (cursor+p.h) ps=true := by
      simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
    have hlo : (p.a:ℝ)≤t := by rw [hh.1.1]; exact ht.1
    by_cases hend : t≤((p.a+p.h:ℚ):ℝ)
    · exact ⟨p,by simp,hh.2.1,hlo,hend⟩
    · have htail : t∈Ico ((cursor+p.h:ℚ):ℝ) 1 := by
        refine ⟨?_,ht.2⟩
        rw [←hh.1.1]
        exact (lt_of_not_ge hend).le
      obtain ⟨q,hq,hcheck,hqt⟩ := ih (cursor+p.h) hh.2.2 htail
      exact ⟨q,by simp [hq],hcheck,hqt⟩

/-- Any checked partition and its per-piece uniform bounds supply one DCT bound. -/
theorem uniform_bound {T : Type*} (test : PieceCertificate → Bool) (ps : List PieceCertificate)
    (F : T → ℝ → ℂ) (bound : PieceCertificate → ℝ) (hc : check test 0 ps=true)
    (hb : ∀ p∈ps,test p=true → ∀ x t,t∈Icc (p.a:ℝ) ((p.a+p.h:ℚ):ℝ) → ‖F x t‖≤bound p) :
    ∀ x t,t∈Ioo (0:ℝ) 1 → ‖F x t‖≤ ∑ i : Fin ps.length,|bound (ps.get i)| := by
  intro x t ht
  obtain ⟨p,hp,hcheck,hpt⟩ := covers test ps 0 hc (by
    simpa only [Rat.cast_zero] using (show t∈Ico (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩))
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
  calc
    ‖F x t‖ ≤ bound p := hb p hp hcheck x t hpt
    _ ≤ |bound p| := le_abs_self _
    _ = |bound (ps.get i)| := by rw [hi]
    _ ≤ ∑ j : Fin ps.length,|bound (ps.get j)| :=
      Finset.single_le_sum (f := fun j => |bound (ps.get j)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

#print axioms covers
#print axioms uniform_bound
end PeriodPartition
end CatalanCore.Uniform.Decay.Machine.Direct
