module

public import CatalanCore.Uniform.Decay.Class.CurveSignRealBank

@[expose] public section

namespace CatalanCore.Uniform.Decay.CurveSign

open Set

/-- Strictly ordered exact cuts partition their real interval away from the
marked points. Each unmarked point belongs to one adjacent open bank. -/
theorem exists_unique_realTrace_cell {n : ℕ} (cut : Fin (n + 1) → EReal)
    (ordered : StrictMono cut) {x : ℝ}
    (between : x ∈ realOpenInterval (cut 0) (cut (Fin.last n)))
    (unmarked : ∀ j, (x : EReal) ≠ cut j) :
    ∃! i : Fin n, x ∈ realOpenInterval (cut i.castSucc) (cut i.succ) := by
  classical
  change cut 0 < (x : EReal) ∧ (x : EReal) < cut (Fin.last n) at between
  let above := (Finset.univ : Finset (Fin (n + 1))).filter fun j => (x : EReal) < cut j
  have lastAbove : Fin.last n ∈ above :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, between.2⟩
  have nonempty : above.Nonempty := ⟨Fin.last n, lastAbove⟩
  let j := above.min' nonempty
  have jAbove : (x : EReal) < cut j :=
    (Finset.mem_filter.mp (Finset.min'_mem above nonempty)).2
  have jNotZero : j ≠ 0 := fun h => by
    rw [h] at jAbove
    exact (not_lt_of_ge between.1.le) jAbove
  let i := j.pred jNotZero
  have succ_eq : i.succ = j := Fin.succ_pred j jNotZero
  have iBelow : cut i.castSucc < (x : EReal) := by
    rcases lt_trichotomy (cut i.castSucc) (x : EReal) with lower | same | higher
    · exact lower
    · exact (unmarked i.castSucc same.symm).elim
    · have iAbove : i.castSucc ∈ above :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, higher⟩
      have minimum : j ≤ i.castSucc := above.min'_le i.castSucc iAbove
      rw [← succ_eq] at minimum
      have beforeNext : i.castSucc < i.succ := Nat.lt_succ_self i.val
      exact (not_le_of_gt beforeNext minimum).elim
  have iUpper : (x : EReal) < cut i.succ := by rwa [succ_eq]
  refine ⟨i, ⟨iBelow, iUpper⟩, ?_⟩
  intro q hq
  change cut q.castSucc < (x : EReal) ∧ (x : EReal) < cut q.succ at hq
  by_contra different
  rcases lt_or_gt_of_ne different with earlier | later
  · have hle : q.succ ≤ i.castSucc := Nat.succ_le_of_lt earlier
    exact (not_lt_of_ge ((ordered.monotone hle).trans iBelow.le)) hq.2
  · have hle : i.succ ≤ q.castSucc := Nat.succ_le_of_lt later
    have hiAbove : (x : EReal) < cut i.succ := by rwa [succ_eq]
    exact (not_lt_of_ge ((ordered.monotone hle).trans hq.1.le)) hiAbove

/-- Assemble the signed real trace from the checked readings on its adjacent
banks. The marked points themselves retain their separate exact endpoint data. -/
theorem realTrace_table_of_bank_readings {n : ℕ} (cut level : Fin (n + 1) → EReal)
    (ordered : StrictMono cut) (u : ℝ → ℝ)
    (readings : ∀ i : Fin n,
      RealTraceReading u (cut i.castSucc) (cut i.succ) (level i.castSucc) (level i.succ)) :
    ∀ x ∈ realOpenInterval (cut 0) (cut (Fin.last n)),
      (∀ j, (x : EReal) ≠ cut j) →
      ∃! i : Fin n, x ∈ realOpenInterval (cut i.castSucc) (cut i.succ) ∧
        RealTraceReading u (cut i.castSucc) (cut i.succ) (level i.castSucc) (level i.succ) := by
  intro x hx unmarked
  obtain ⟨i, hi, unique⟩ := exists_unique_realTrace_cell cut ordered hx unmarked
  exact ⟨i, ⟨hi, readings i⟩, fun q hq => unique q hq.1⟩

end CatalanCore.Uniform.Decay.CurveSign

#print axioms CatalanCore.Uniform.Decay.CurveSign.exists_unique_realTrace_cell
#print axioms CatalanCore.Uniform.Decay.CurveSign.realTrace_table_of_bank_readings

