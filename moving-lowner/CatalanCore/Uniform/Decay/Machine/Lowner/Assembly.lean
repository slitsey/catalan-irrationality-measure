module
public import CatalanCore.Uniform.Decay.Machine.Lowner.MinorGas
public import CatalanCore.Uniform.Decay.Machine.Lowner.OpeningCost
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Filter CatalanCore.Uniform.Decay.Class
open scoped BigOperators

theorem oriented_determinant_le_gas (D : ClassDRationalDesign) (x : ℝ) (U : OrientedArc x 1)
    (hΓ : AllowedContour D (resolve D x) (reflectedContour U.γ)) (ρ : ℝ)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ i : D.familyOf.ι,D.familyOf.Adm i →
      D.toClassDDesign.nativeScale i=n → ∀ h : ℂ,‖h‖≤Real.exp (-ρ*(n : ℝ)) →
      ‖Polynomial.aeval ((D.centre : ℂ)+h) (D.familyOf.Q i)‖ ≤
        Real.exp (ε*(n : ℝ)^2)*
          (ep D).Z (resolve D x) (fun _ => reflectedContour U.γ) (N D (mode D i)) 1 n ρ := by
  classical
  have hx : x<0 := by simpa only [resolve_crossing] using hΓ.1
  have hε2 : 0<ε/2 := by linarith
  obtain ⟨K,hK⟩ := opened_count_linear D
  obtain ⟨C,hC⟩ := interiorHelperSites_card_linear D x hx
  have hclear : FarCrossing D x := by simpa only [resolve_crossing] using hΓ.2.1
  filter_upwards [minor_le_gas_eventually D x U hΓ ρ hε2,
    opening_cost_eventually C K hε2,hclear.scaled_clear]
    with n hminor hcost hn i hi hs h hh
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn.1
  let P := referencePaths D (U.scale n hnR) (mul_neg_of_pos_of_neg hnR hx) hn.2
  have hP : P.crossing=(n : ℝ)*x := rfl
  let a := (interiorHelperSites D i.1 x n).card
  let N := i.2.card+(D.geometry i.1).k
  let Z := (ep D).Z (resolve D x) (fun _ => reflectedContour U.γ) (Lowner.N D (mode D i)) 1 n ρ
  let e := Real.exp (ε/2*(n : ℝ)^2)
  have hz0 : 0≤Z := epZ_nonnegative D (resolve D x) (reflectedContour U.γ) ρ (mode D i) n
  have hN : N≤K*n := by
    have hb := hK n hn.1 i hs (Finset.univ : Finset i.2)
    simp only [Finset.card_univ,Fintype.card_coe] at hb
    dsimp [N]
    omega
  have hL : i.2.card≤K*n := (Nat.le_add_right _ _).trans hN
  have ha : a≤C*n := hC n i.1 hn.1 hs
  have hsum : ∀ T : Finset i.2,
      ‖h‖^(D.toClassDDesign.probeNodes i T).card*minorArcIntegral D U.γ n P i T ≤
        e*((a+1 : ℕ) : ℝ)^N*Z := by
    intro T
    have hb := hminor P hP i hi hs T h hh
    have hT : T.card ≤ i.2.card := by simpa using T.card_le_univ
    have hp : (((a+1 : ℕ) : ℝ)^(T.card+(D.geometry i.1).k))≤((a+1 : ℕ) : ℝ)^N :=
      pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) a; push_cast; linarith)
        (Nat.add_le_add_right hT _)
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le) hz0)
  have hc := hcost a N i.2.card ha hN hL
  calc
    _ ≤ ∑ T∈(Finset.univ : Finset i.2).powerset,
        ‖h‖^(D.toClassDDesign.probeNodes i T).card*minorArcIntegral D U.γ n P i T :=
      displaced_opened_bound D U P hn.1 hP i h
    _ ≤ ∑ _T∈(Finset.univ : Finset i.2).powerset,e*((a+1 : ℕ) : ℝ)^N*Z :=
      Finset.sum_le_sum (fun T _ => hsum T)
    _ = e*((2 : ℝ)^i.2.card*((a+1 : ℕ) : ℝ)^N)*Z := by
      simp only [Finset.sum_const,Finset.card_powerset,Finset.card_univ,Fintype.card_coe,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      ring
    _ ≤ e*Real.exp (ε/2*(n : ℝ)^2)*Z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le) hz0
    _ = _ := by
      dsimp [e,Z]
      rw [← Real.exp_add]
      congr 2
      ring

#print axioms oriented_determinant_le_gas
end CatalanCore.Uniform.Decay.Machine.Lowner
