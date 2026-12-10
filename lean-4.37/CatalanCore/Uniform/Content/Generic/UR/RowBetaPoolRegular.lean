module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPoolGeometry

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanMeasure.Parametric

/-- The finite regularity used to recover the column polynomial at
every residue. It follows just from p ≤ n. -/
theorem betaWholeTooth_exists (P : Parameters) {p s : ℕ} (hs : s < p) (hn : p ≤ P.n 1) :
    ∃ J : ℕ, P.b 1 ≤ J*p+s ∧ (J+P.q 1/p)*p+s < P.L 1 := by
  let b := P.b 1
  let J := b/p + if s < b%p then 1 else 0
  have hb := Nat.mod_add_div b p
  have hq := Nat.mod_add_div (P.q 1) p
  have hs' := Nat.mod_lt b (show 0 < p by omega)
  have hJ : b ≤ J*p+s ∧ J*p+s < b+p := by
    unfold J
    rw [Nat.add_mul, Nat.mul_comm (b/p) p]
    split_ifs <;> simp <;> omega
  refine ⟨J,hJ.1,?_⟩
  rw [Nat.add_mul,Nat.mul_comm (P.q 1/p) p]
  unfold Parameters.L
  omega

theorem betaPoolActiveColumn (P : Parameters) {p s : ℕ} (hs : s < p) (hn : p ≤ P.n 1) :
    ∃ j : ℕ, j ∈ betaPoolJ P p ∨
      (P.b 1%p ≤ s ∧ j = P.b 1/p) ∨
      (s < P.L 1%p ∧ j = P.L 1/p-P.q 1/p) := by
  obtain ⟨j,hb,hL⟩ := betaWholeTooth_exists P hs hn
  have hp : 0 < p := by omega
  refine ⟨j,(betaPoolJ_window P hs hn).mp ⟨(betaToothEndpoint_le_iff _ _ _ _ hp).mpr hb,?_⟩⟩
  have h := not_le_of_gt hL
  simpa only [← not_le, ← betaToothEndpoint_le_iff (P.L 1) p s (j+P.q 1/p) hp, Nat.cast_add]
    using h

end CatalanCore.Uniform.Content.Generic.UR
