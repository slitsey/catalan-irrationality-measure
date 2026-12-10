module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPoolAssembly
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPoolLocal

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Finset CatalanMeasure.Parametric

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

def betaPoolPolynomialF (P : Parameters) (v : (Fin p × BetaPoolCoordinate P p) → ZMod p) :
    (ZMod p)[X] :=
  betaPoolAssemblePoly (P.H 1+1) p fun u s => betaPoolPhi P p u (fun a => v (s,a))

def betaPoolPolynomialG (P : Parameters) (v : (Fin p × BetaPoolCoordinate P p) → ZMod p) :
    (ZMod p)[X] :=
  betaPoolAssemblePoly (P.H 1+1) p fun u s => betaPoolGamma P p u (fun a => v (s,a))

private theorem betaPoolCoefficient_large (P : Parameters) (s : Fin p) {u : ℕ}
    (hu : P.H 1+1 ≤ u) : P.H 1+p ≤ u*p+s.val := by
  have hm := Nat.mul_le_mul_right p hu
  rw [Nat.add_mul,Nat.one_mul] at hm
  have hHp : P.H 1 ≤ P.H 1*p := by
    simpa using (Nat.mul_le_mul_left (P.H 1) (Nat.succ_le_of_lt hp.out.pos))
  omega

theorem betaPoolPolynomialF_coeff (P : Parameters) (v : (Fin p × BetaPoolCoordinate P p) → ZMod p)
    (hv : ∀ s, betaPoolLocalZero P s (fun a => v (s,a))) (u : ℕ) (s : Fin p) :
    (betaPoolPolynomialF P v).coeff (u*p+s) = betaPoolPhi P p u (fun a => v (s,a)) := by
  rw [betaPoolPolynomialF, betaPoolAssemblePoly_coeff]
  split_ifs with hu
  · rfl
  · exact (betaPoolLocalPhi_high (hv s) (betaPoolCoefficient_large P s (by omega))).symm

theorem betaPoolPolynomialG_coeff (P : Parameters) (v : (Fin p × BetaPoolCoordinate P p) → ZMod p)
    (hv : ∀ s, betaPoolLocalZero P s (fun a => v (s,a))) (u : ℕ) (s : Fin p) :
    (betaPoolPolynomialG P v).coeff (u*p+s) = betaPoolGamma P p u (fun a => v (s,a)) := by
  rw [betaPoolPolynomialG, betaPoolAssemblePoly_coeff]
  split_ifs with hu
  · rfl
  · have he := betaPoolCoefficient_large P s (by omega : P.H 1+1 ≤ u)
    exact (betaPoolLocalGamma_support (hv s) (by omega)).symm

private theorem betaPool_split (j : ℕ) :
    ∃ u : ℕ, ∃ s : Fin p, j = u*p+s.val :=
  ⟨j/p, ⟨j%p,Nat.mod_lt _ hp.out.pos⟩, by rw [Nat.mul_comm (j/p) p, Nat.add_comm, Nat.mod_add_div]⟩

theorem betaPoolPolynomialG_support (P : Parameters)
    (v : (Fin p × BetaPoolCoordinate P p) → ZMod p)
    (hv : ∀ s, betaPoolLocalZero P s (fun a => v (s,a))) :
    ∀ j ∉ Ico (P.A 1+1) (P.H 1), (betaPoolPolynomialG P v).coeff j = 0 := by
  intro j hj
  obtain ⟨u,s,rfl⟩ := betaPool_split (p:=p) j
  rw [betaPoolPolynomialG_coeff P v hv]
  exact betaPoolLocalGamma_support (hv s) (mem_Ico.not.mp hj)

theorem betaPoolPolynomial_contact (P : Parameters) (v : (Fin p × BetaPoolCoordinate P p) → ZMod p)
    (hv : ∀ s, betaPoolLocalZero P s (fun a => v (s,a))) :
    X^(P.L 1) ∣ betaPoolPolynomialF P v - betaToothContactRoot p*betaPoolPolynomialG P v := by
  rw [X_pow_dvd_iff]
  intro j hj
  obtain ⟨u,s,rfl⟩ := betaPool_split (p:=p) j
  rw [coeff_sub, betaPoolPolynomialF_coeff P v hv, betaPoolLocalPhi_contact (hv s) hj,
    ← betaPoolRoot_expand, betaExpand_mul_tooth hp.out.pos s.isLt, sub_eq_zero]
  simp only [betaPoolPhiContact, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    betaPoolPolynomialG_coeff P v hv]

theorem betaPoolPolynomialF_support (P : Parameters)
    (v : (Fin p × BetaPoolCoordinate P p) → ZMod p)
    (hv : ∀ s, betaPoolLocalZero P s (fun a => v (s,a))) (hA : P.A 1+1 ≤ P.L 1) :
    ∀ j ∉ Ico (P.A 1+1) (P.H 1+p), (betaPoolPolynomialF P v).coeff j = 0 := by
  intro j hj
  by_cases he : j < P.A 1+1
  · have hG : X^(P.A 1+1) ∣ betaPoolPolynomialG P v :=
      X_pow_dvd_iff.mpr fun i hi => betaPoolPolynomialG_support P v hv i
        (fun h => (not_le_of_gt hi) (mem_Ico.mp h).1)
    have hC := X_pow_dvd_iff.mp (betaPoolPolynomial_contact P v hv) j (he.trans_le hA)
    have hD := X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hG (betaToothContactRoot p)) j he
    simpa only [coeff_sub, hD, sub_zero] using hC
  · have hh : P.H 1+p ≤ j := by
      rw [mem_Ico] at hj
      omega
    obtain ⟨u,s,rfl⟩ := betaPool_split (p:=p) j
    rw [betaPoolPolynomialF_coeff P v hv]
    exact betaPoolLocalPhi_high (hv s) hh

end

end CatalanCore.Uniform.Content.Generic.UR
