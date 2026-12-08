module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Algebraic
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.CompactSection

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period
open Set

def Box.carrier {n : ℕ} (b : Box n) : Set (Fin n → ℝ) := {y | InBox b.lo b.hi y}

theorem Box.carrier_compact {n : ℕ} (b : Box n) : IsCompact b.carrier := by
  have he : b.carrier=Icc (fun j => (b.lo j : ℝ)) (fun j => (b.hi j : ℝ)) := by
    ext y
    simp only [Box.carrier,InBox,Set.mem_setOf_eq,Set.mem_Icc,Pi.le_def,forall_and]
  rw [he]
  exact isCompact_Icc

/-- The unique algebraic root of the uniformly checked fibres varies continuously. -/
theorem Box.continuous_family {n : ℕ} (b : Box n) (e : Fin n → Scalar (n+1)) (tlo thi : ℚ)
    (hcheck : b.check e tlo thi=true) :
    ∃g : Icc (tlo : ℝ) thi → (Fin n → ℝ),Continuous g ∧
      ∀t,InBox b.lo b.hi (g t) ∧ ∀y,InBox b.lo b.hi y →
        (algebraicValue e t.val y=0 ↔ y=g t) := by
  classical
  let T := Icc (tlo : ℝ) thi
  let K := b.carrier
  letI : CompactSpace K := isCompact_iff_compactSpace.mp b.carrier_compact
  let F : T×K → (Fin n → ℝ) := fun p => algebraicValue e p.1.val p.2.val
  have hpack : Continuous (fun p : T×K => (Fin.cons p.1.val p.2.val : Fin (n+1) → ℝ)) := by
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact continuous_subtype_val.comp continuous_fst
    · exact (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    exact (Scalar.contDiff (e i)).continuous.comp hpack
  have hex : ∀t : T,∃!y : K,F (t,y)=0 := by
    intro t
    obtain ⟨y,hy,huniq⟩ := b.check_sound e tlo thi hcheck t.val t.property
    refine ⟨⟨y,hy.1⟩,hy.2,?_⟩
    intro z hz
    apply Subtype.ext
    exact huniq z.val ⟨z.property,hz⟩
  obtain ⟨g,hg,hzero,huniq⟩ := continuous_zero_section F hF hex
  refine ⟨fun t => (g t).val,continuous_subtype_val.comp hg,?_⟩
  intro t
  refine ⟨(g t).property,fun y hy => ⟨?_,?_⟩⟩
  · intro hz
    exact congrArg Subtype.val (huniq t ⟨y,hy⟩ hz)
  · intro he
    rw [he]
    exact hzero t

def Box.inside {n : ℕ} (small wide : Box n) : Bool :=
  (List.finRange n).all (fun j => decide (wide.lo j≤small.lo j ∧ small.hi j≤wide.hi j))

theorem Box.inside_sound {n : ℕ} (small wide : Box n) (h : small.inside wide=true)
    {y : Fin n → ℝ} (hy : InBox small.lo small.hi y) : InBox wide.lo wide.hi y := by
  have hh : ∀j,wide.lo j≤small.lo j ∧ small.hi j≤wide.hi j := by
    simpa only [Box.inside,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq] using h
  intro j
  have hl : (wide.lo j : ℝ)≤small.lo j := by exact_mod_cast (hh j).1
  have hu : (small.hi j : ℝ)≤wide.hi j := by exact_mod_cast (hh j).2
  exact ⟨hl.trans (hy j).1,(hy j).2.trans hu⟩

/-- A sharper checked endpoint box contains the same zero by uniqueness in the wide box. -/
theorem Box.sharp_mem {n : ℕ} (small wide : Box n) (e : Fin n → Scalar (n+1)) (t : ℚ)
    (hsub : small.inside wide=true) (hcheck : small.check e t t=true) (y : Fin n → ℝ)
    (huniq : ∀z,InBox wide.lo wide.hi z → algebraicValue e (t : ℝ) z=0 → z=y) :
    InBox small.lo small.hi y := by
  obtain ⟨z,hz,_⟩ := small.check_sound e t t hcheck (t : ℝ) ⟨le_rfl,le_rfl⟩
  have he := huniq z (small.inside_sound wide hsub hz.1) hz.2
  simpa only [he] using hz.1

#print axioms Box.continuous_family
#print axioms Box.sharp_mem
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period
