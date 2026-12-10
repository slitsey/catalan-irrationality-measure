module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDCarrier
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDMeasure
public import CatalanCore.Uniform.Root.ClassD.Descriptors
public import CatalanCore.Uniform.Decay.Class.ClassDD10Design

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.ClassD

open Filter
open scoped BigOperators
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Content.Shape
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanFrames.P6

theorem chi3PureCarrier_covers : chi3PureTranslatedArm.Covers :=
  by decide +kernel

theorem chi3PureCarrier_lattice : ArmCarrierLattice chi3PureTranslatedArm := by decide +kernel

noncomputable abbrev chi3PureCarrier : ClassDDesign :=
  armClassDCarrier chi3PureTranslatedArm chi3PureCarrier_covers chi3PureCarrier_lattice

private noncomputable abbrev R : ClassDRationalDesign :=
  armRationalCarrier chi3PureTranslatedArm chi3PureCarrier_covers chi3PureCarrier_lattice

private theorem pole_eq {P Q : ClassDPole} (hs : P.offset = Q.offset) (ho : P.order = Q.order)
    (hw : P.weight = Q.weight) (hh : P.head = Q.head) (hr : P.headRate = Q.headRate)
    (he : P.headError = Q.headError) : P = Q := by
  cases P
  cases Q
  simp_all

private theorem head_eq_of_rate (P Q : ClassDPole) (r n : ℕ)
    (hP : |(P.head r : ℝ) - (P.headRate : ℝ) * (n : ℝ)| ≤ 0)
    (hQ : |(Q.head r : ℝ) - (Q.headRate : ℝ) * (n : ℝ)| ≤ 0)
    (hr : P.headRate = Q.headRate) :
    P.head r = Q.head r := by
  rw [hr] at hP
  have h₁ := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hP (abs_nonneg _)))
  have h₂ := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hQ (abs_nonneg _)))
  exact_mod_cast h₁.trans h₂.symm

private theorem pure_count : R.poleCount = 3 := by decide +kernel

private theorem pure_pole (j : Fin 3) :
    R.pole (Fin.cast pure_count.symm j) = D10.poles j := by
  let i := Fin.cast pure_count.symm j
  have hr : (R.pole i).headRate = (D10.poles j).headRate := by
    fin_cases j <;> decide +kernel
  have hs : (R.pole i).offset = (D10.poles j).offset := by
    fin_cases j <;> decide +kernel
  have ho : (R.pole i).order = (D10.poles j).order := by
    fin_cases j <;> decide +kernel
  have hw : (R.pole i).weight = (D10.poles j).weight := by
    fin_cases j <;> decide +kernel
  have he₁ : (R.pole i).headError = 0 := rfl
  have he₂ : (D10.poles j).headError = 0 := by fin_cases j <;> rfl
  refine pole_eq hs ho hw ?_ hr (he₁.trans he₂.symm)
  funext r
  apply head_eq_of_rate _ _ r (131040 * r) _ _ hr
  · have hs₁ : R.stride = 131040 := rfl
    simpa only [he₁, hs₁] using R.head_close r i
  · have h := D10.design.head_close r j
    change |((D10.poles j).head r : ℝ) - ((D10.poles j).headRate : ℝ) *
      (↑(131040 * r) : ℝ)| ≤ (D10.poles j).headError at h
    simpa only [he₂] using h

private theorem pure_sum {α : Type*} [AddCommMonoid α] (f : ClassDPole → α) :
    (∑ j, f (R.pole j)) = ∑ j, f (D10.poles j) := by
  rw [← (finCongr pure_count.symm).sum_comp (fun j => f (R.pole j))]
  exact Finset.sum_congr rfl fun j _ => congrArg f (pure_pole j)

private theorem classDDesign_eq {F G : ClassDDesign}
    (hc : F.centre = G.centre) (hs : F.stride = G.stride) (hg : F.geometry = G.geometry)
    (hv : F.value = G.value) (hd : F.diagonal = G.diagonal)
    (ht : F.depth = G.depth) (hb : F.depthBound = G.depthBound) : F = G := by
  cases F
  cases G
  simp_all

/-- The generalized carrier recovers the established pure-curve family
at its original centre, rank scale, and deletion depth. -/
theorem chi3PureCarrier_eq : chi3PureCarrier = D10.design.toClassDDesign := by
  refine classDDesign_eq (F := chi3PureCarrier) (G := D10.design.toClassDDesign)
    ?_ rfl ?_ ?_ ?_ rfl rfl
  · change R.centre = chi3L2
    rw [R.centre_eq, D10.centre_eq_tsum]
    exact pure_sum (fun P => ∑' k : ℕ, (P.diagonalTerm k : ℝ))
  · funext r
    have hc : 2 * armModeRankSuffix (armCarrierMode chi3PureTranslatedArm) = 27 / 80 := by
      decide +kernel
    change R.geometry r = D10.design.geometry r
    rw [R.geometry_eq, D10.design.geometry_eq]
    change (altGeom (2 * armModeRankSuffix (armCarrierMode chi3PureTranslatedArm)) _).geometry
      (131040 * r) = (altGeom (27 / 80) _).geometry (131040 * r)
    congr 2
  · funext r i
    change R.value r i = D10.design.value r i
    rw [R.value_eq, D10.design.value_eq]
    exact pure_sum (fun P => ∑ k ∈ Finset.range i, P.increment r k)
  · funext r i
    change R.diagonal r i = D10.design.diagonal r i
    rw [R.diagonal_eq, D10.design.diagonal_eq]
    exact pure_sum (fun P => ∑ k ∈ Finset.range (i + P.head r), P.diagonalTerm k)

#print axioms chi3PureCarrier_eq

end CatalanCore.Uniform.ClassD
