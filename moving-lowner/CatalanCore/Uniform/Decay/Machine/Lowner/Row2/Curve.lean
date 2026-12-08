module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve.Inputs
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve.Deficit
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve.Deck
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve
open Set MeasureTheory Numbers
open CatalanCore.Uniform.Decay.Class

/-- Final pilot link from the physical Sheet/Trace charge and the actual
complex second primitive. Every energy and numerical bound is derived. -/
theorem pilot_of_physical {s : ℚ} {hs : s=1/3 ∨ s=2/3} {v : Values} {j : ℝ}
    (P : PhysicalData s hs v j) (hv : AlgebraicN1 v) (hb : Box v)
    (hj : j < -(g:ℝ)) (hUj : Energy.row2U v j=0) :
    Nonempty (Root.PilotCurve (Root.design s hs)) := by
  have hj0 : j < 0 := by
    have hg : (0:ℝ)<g := by norm_num [g]
    linarith
  have hprobe : ∀ k : Fin (Root.design s hs).blocks.common.n, ∀ t ∈ Icc
      (((Root.design s hs).blocks.common.block k).u:ℝ)
      (((Root.design s hs).blocks.common.block k).v:ℝ),
      -(80129/10000:ℝ) ≤ idealGap (Root.design s hs) P.σ (L0 v) t := by
    intro k t ht
    obtain ⟨hlo,hhi⟩ := common_interval s hs k
    have ht' : t ∈ Icc (0:ℝ) 1 := by simpa only [hlo,hhi,Rat.cast_zero,Rat.cast_one] using ht
    rw [P.real_trace t (by linarith [ht'.1])]
    have hu := P.probe_max t ht'
    have hn := Value.twice_U_upper v hb
    linarith
  have hdd : helperDeficit (Root.design s hs)
      (fun t : ℝ => idealGap (Root.design s hs) P.σ (L0 v) t) j ≤ Value.deficit v j :=
    (deficit_eq s hs v hv hj _ P.boundary P.real_trace).le
  obtain ⟨x,C,_,_,_,_,hpt,hΓ,hS,hD⟩ := exists_solving_charge_of_support
    (Root.design s hs) P.σ P.ball P.mass (L0 v) j (Value.deficit v j) (80129/10000)
    hj0 P.symmetric P.boundary P.freeArc P.support P.zero hprobe hdd
    (Value.loss:ℝ) Value.loss_pos
  refine ⟨⟨C,x,hpt,hΓ,hS,?_⟩⟩
  rw [hD,P.ideal_rate hv hj hUj,Root.design_mass]
  simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using Value.rate_after_loss v hb

/-- A uniform physical charge construction for the certified data supplies
the pilot without any numerical or energy hypotheses. -/
theorem exists_pilot (s : ℚ) (hs : s=1/3 ∨ s=2/3)
    (hphysical : ∀ (v : Values) (j : ℝ), N1 v j → Box v → Energy.row2U v j=0 → N2 v.v →
      0 < j+(Energy.row2Charges.map fun q => q.2*q.1).sum/2 → Nonempty (PhysicalData s hs v j)) :
    Nonempty (Root.PilotCurve (Root.design s hs)) := by
  obtain ⟨v,j,hn,hb,_,hUj,hN2,_,_,hh⟩ := Value.exists_values
  obtain ⟨P⟩ := hphysical v j hn hb hUj hN2 hh
  exact pilot_of_physical P hn.toAlgebraicN1 hb hn.j_lt hUj

#print axioms complexV_deck_of_cover
#print axioms reversed_deck_derivative
#print axioms pilot_of_physical
#print axioms exists_pilot
end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve
