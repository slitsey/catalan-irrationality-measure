module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPoolRoots
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPoolColumns
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Matrix Finset CatalanMeasure.Parametric CatalanCore.Uniform.Content.Generic.HOL
open scoped fwdDiff

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem betaPoolPolynomial_injective (P : Parameters) (hn : p ≤ P.n 1)
    {v w : (Fin p × BetaPoolCoordinate P p) → ZMod p}
    (hv : ∀ s, betaPoolLocalZero P s (fun a => v (s,a)))
    (hw : ∀ s, betaPoolLocalZero P s (fun a => w (s,a)))
    (hF : betaPoolPolynomialF P v = betaPoolPolynomialF P w)
    (hG : betaPoolPolynomialG P v = betaPoolPolynomialG P w) : v = w := by
  funext x
  obtain ⟨s,u⟩ := x
  rcases u with u | u|u
  · have he := congrArg (fun Q : (ZMod p)[X] => Q.coeff (u.val*p+s.val)) hG
    simpa only [betaPoolPolynomialG_coeff P v hv,betaPoolPolynomialG_coeff P w hw,
      betaPoolGamma,dif_pos u.property,LinearMap.proj_apply] using he
  · have hu : P.L 1/p ≤ u.val := (mem_Ico.mp u.property).1
    have he := congrArg (fun Q : (ZMod p)[X] => Q.coeff (u.val*p+s.val)) hF
    simpa only [betaPoolPolynomialF_coeff P v hv,betaPoolPolynomialF_coeff P w hw,
      betaPoolPhi,if_neg (not_lt_of_ge hu),betaPoolPhiFree,dif_pos u.property,LinearMap.proj_apply] using he
  · cases u
    obtain ⟨j,hb,hL⟩ := betaWholeTooth_exists P s.isLt hn
    have h₁ := betaPoolPi_tooth P v hv hn j s hb hL
    have h₂ := betaPoolPi_tooth P w hw hn j s hb hL
    dsimp only at h₁ h₂
    rw [hF,hG] at h₁
    exact h₁.trans h₂.symm

/-- A kernel vector of the actual digit-jet system determines a
kernel vector of the actual normalized raw matrix, injectively. -/
theorem betaActualPool_corank_le (S : BetaScheme) (N : ℕ) (hp₂ : p ≠ 2)
    (hH : (betaParametersAt S N).H 1 < p^2)
    (hg : 2*(betaParametersAt S N).g 1 < (betaParametersAt S N).n 1)
    (hn : p ≤ (betaParametersAt S N).n 1) :
    Module.finrank (ZMod p) (betaActualJetMatrix (betaParametersAt S N) p).mulVecLin.ker ≤
      (betaParametersAt S N).n 1 - (betaDigitMatrix S N p).rank := by
  classical
  let P := betaParametersAt S N
  let E := (betaActualJetMatrix P p).mulVecLin.ker
  let K := (betaDigitMatrix S N p)ᵀ.mulVecLin.ker
  have hrank : Module.finrank (ZMod p) K = P.n 1 - (betaDigitMatrix S N p).rank := by
    have h := (betaDigitMatrix S N p)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin, rank_transpose] at h
    simp only [Module.finrank_pi, Fintype.card_fin] at h
    change _ + Module.finrank (ZMod p) K = P.n 1 at h
    omega
  rw [← hrank]
  change Module.finrank (ZMod p) E ≤ Module.finrank (ZMod p) K
  have hA : P.A 1+1 ≤ P.L 1 := by
    change 2*P.g 1 < P.n 1 at hg
    dsimp [Parameters.A, Parameters.L]
    omega
  have hlocal (v : E) (s : Fin p) : betaPoolLocalZero P s (fun a => v.val (s,a)) :=
    ((betaActualJetKernel_iff P p v.val).mp v.property).1 s
  have hc (v : E) : ∃ c : K,
      betaPoolPolynomialF P v.val = ∑ r, C (c.val r)*betaRowF P 1 p r ∧
      betaPoolPolynomialG P v.val = ∑ r, C (c.val r)*betaRowG P 1 p r := by
    obtain ⟨hF,hG⟩ := betaPoolPolynomial_roots P v.val v.property hp₂ hA
    obtain ⟨c,ecF,ecG⟩ := (betaDigitRow_image P 1 hp₂ hH hg _ _).mpr
      ⟨betaPoolPolynomialF_support P v.val (hlocal v) hA,
        betaPoolPolynomialG_support P v.val (hlocal v),
        hF,hG,betaPoolPolynomial_contact P v.val (hlocal v)⟩
    have hk : c ∈ K := by
      apply (betaDigitKernel_filter_iff S N p c).mpr
      rw [← ecF, ← ecG]
      exact betaPoolPolynomial_filter P v.val v.property hp₂ hn
    exact ⟨⟨c,hk⟩,ecF,ecG⟩
  choose f hfF hfG using hc
  have hinj : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    have heF := hfF v
    have heG := hfG v
    rw [h,← hfF w] at heF
    rw [h,← hfG w] at heG
    exact betaPoolPolynomial_injective P hn (hlocal v) (hlocal w) heF heG
  letI : Fintype E := Fintype.ofFinite E
  letI : Fintype K := Fintype.ofFinite K
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Module.card_eq_pow_finrank (K := ZMod p) (V := E),
    Module.card_eq_pow_finrank (K := ZMod p) (V := K),ZMod.card] at hcard
  by_contra! h
  exact (not_lt_of_ge hcard) (Nat.pow_lt_pow_right (by have := Fact.out (p := p.Prime); exact this.one_lt) h)

end

end CatalanCore.Uniform.Content.Generic.UR
