module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityAffineControl
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityCompact
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityPartition

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

theorem Affine.floor_control (a : Affine) (env : List ℤ) (b X : ℝ) (hb : 0 < b)
    (htie : a.FloorTie env) :
    TubeControl (fun n p => 0 < n → 0 < p → b ≤ (p : ℝ) / n → (p : ℝ) / n ≤ X →
      ⌊a.disc env n p⌋ = ⌊a.cont env ((p : ℝ) / n)⌋) := by
  obtain ⟨K, hK⟩ := IExpr.exists_compact_bound (.floor a) env b X hb
  let ks := GExpr.indices (-(K : ℤ)) ((K : ℤ) + 1)
  have hc : TubeControl (fun n p => ∀ k ∈ ks, 0 < n → 0 < p →
      ((k : ℝ) ≤ a.disc env n p ↔ (k : ℝ) ≤ a.cont env ((p : ℝ) / n))) := by
    apply TubeControl.all_list
    intro k _
    simpa using a.threshold_control env k false (a.floor_comparison_tie env k htie)
  apply hc.imp
  intro n p h hn hp hbx hxX
  let j : ℤ := ⌊a.cont env ((p : ℝ) / n)⌋
  have hbound : -(K : ℤ) ≤ j ∧ j ≤ K := by
    have hv := hK ((p : ℝ) / n) hbx hxX
    simp only [IExpr.cont] at hv
    have hreal := abs_le.mp hv
    change -(K : ℤ) ≤ ⌊a.cont env ((p : ℝ) / n)⌋ ∧ ⌊a.cont env ((p : ℝ) / n)⌋ ≤ K
    exact ⟨by exact_mod_cast hreal.1, by exact_mod_cast hreal.2⟩
  have hj : j ∈ ks := (mem_indices_iff _ _ _).mpr ⟨hbound.1, by omega⟩
  have hjp : j + 1 ∈ ks := (mem_indices_iff _ _ _).mpr ⟨by omega, by omega⟩
  have hl : (j : ℝ) ≤ a.disc env n p := (h j hj hn hp).mpr (Int.floor_le _)
  have hucont : a.cont env ((p : ℝ) / n) < ((j + 1 : ℤ) : ℝ) := by
    simpa only [Int.cast_add, Int.cast_one] using Int.lt_floor_add_one (a.cont env ((p : ℝ) / n))
  have hu : a.disc env n p < ((j + 1 : ℤ) : ℝ) := by
    apply lt_of_not_ge
    intro hbad
    exact (not_le.mpr hucont) ((h (j + 1) hjp hn hp).mp hbad)
  apply Int.floor_eq_iff.mpr
  exact ⟨hl, by simpa only [Int.cast_add, Int.cast_one] using hu⟩

/-- All integer expressions agree outside finitely many compact floor-transition tubes. -/
theorem IExpr.control (a : IExpr) (env : List ℤ) (b X : ℝ) (hb : 0 < b)
    (htie : a.ZeroTies env) :
    TubeControl (fun n p => 0 < n → 0 < p → b ≤ (p : ℝ) / n → (p : ℝ) / n ≤ X →
      a.disc env n p = a.cont env ((p : ℝ) / n)) := by
  revert htie
  induction a with
  | coefficient c => intro _; exact TubeControl.of_forall (by intros; rfl)
  | floor a => intro htie; exact a.floor_control env b X hb htie
  | add a c iha ihc =>
      rintro ⟨ha, hc⟩
      apply ((iha ha).and (ihc hc)).imp
      intro n p h hn hp hbx hxX
      simp only [IExpr.disc, IExpr.cont, h.1 hn hp hbx hxX, h.2 hn hp hbx hxX]
  | neg a ih =>
      intro ha
      apply (ih ha).imp
      intro n p h hn hp hbx hxX
      exact congrArg (fun z : ℤ => -z) (h hn hp hbx hxX)
  | mul a c iha ihc =>
      rintro ⟨ha, hc⟩
      apply ((iha ha).and (ihc hc)).imp
      intro n p h hn hp hbx hxX
      simp only [IExpr.disc, IExpr.cont, h.1 hn hp hbx hxX, h.2 hn hp hbx hxX]
  | mod a m ih =>
      intro ha
      apply (ih ha).imp
      intro n p h hn hp hbx hxX
      exact congrArg (fun z : ℤ => z % (m : ℤ)) (h hn hp hbx hxX)

theorem Guard.control (g : Guard) (env : List ℤ) (b X : ℝ) (hb : 0 < b)
    (htie : g.ZeroTies env) :
    TubeControl (fun n p => 0 < n → 0 < p → b ≤ (p : ℝ) / n → (p : ℝ) / n ≤ X →
      (g.disc env n p ↔ g.cont env ((p : ℝ) / n))) := by
  revert htie
  induction g with
  | affine a strict =>
      intro htie
      have hc := a.threshold_control env 0 strict (a.guard_comparison_tie env strict htie)
      apply hc.imp
      intro n p h hn hp _ _
      simpa only [Guard.disc, Guard.cont, Int.cast_zero] using h hn hp
  | integer a c strict =>
      rintro ⟨ha, hc⟩
      apply ((a.control env b X hb ha).and (c.control env b X hb hc)).imp
      intro n p h hn hp hbx hxX
      simp only [Guard.disc, Guard.cont, h.1 hn hp hbx hxX, h.2 hn hp hbx hxX]
  | and a c iha ihc =>
      rintro ⟨ha, hc⟩
      apply ((iha ha).and (ihc hc)).imp
      intro n p h hn hp hbx hxX
      exact and_congr (h.1 hn hp hbx hxX) (h.2 hn hp hbx hxX)
  | or a c iha ihc =>
      rintro ⟨ha, hc⟩
      apply ((iha ha).and (ihc hc)).imp
      intro n p h hn hp hbx hxX
      exact or_congr (h.1 hn hp hbx hxX) (h.2 hn hp hbx hxX)
  | not a ih =>
      intro ha
      apply (ih ha).imp
      intro n p h hn hp hbx hxX
      exact not_congr (h hn hp hbx hxX)

#print axioms Affine.floor_control
#print axioms IExpr.control
#print axioms Guard.control

end CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
