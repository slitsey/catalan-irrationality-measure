module

public import CatalanCore.Uniform.Decay.Machine.Gas.Curve
public import CatalanCore.Uniform.Decay.Machine.Gas.Potential
public import CatalanCore.Uniform.Decay.Machine.Gas.Harmonic

@[expose] public section
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine
open MeasureTheory Filter Topology CatalanCore.Decay.WeakGas CatalanCore.Decay.ComplexEnergy
  CatalanCore.Decay.SignedEnergy
open scoped Laplacian ContDiff

/-- The equilibrium field minus the curve function is the level off a finite set. -/
theorem Curve.phi_sub_u_eq_aux {ep : EP} (C : Curve ep) {ρ α CN : ℝ}
    (hα : 0 < α) (hC : C.Solves ρ α CN) (k : Fin ep.nSp) :
    ∃ F : Finset ℂ, ∀ z ∉ F, C.Φ k (z, 0, 0) - C.u k z = C.ℓ k := by
  classical
  obtain ⟨b, A, hb, hA, hball⟩ := hC.regular.ball
  let v (p : Fin ep.nPl) (l : Fin ep.nSp) (z : ℂ) : ℝ :=
    potC (C.plane p l) (ep.image p k (z, 0, 0))
  let V (z : ℂ) : ℝ := ∑ p, ep.chargeR p k * ∑ l, ep.chargeR p l * v p l z
  let g (z : ℂ) : ℝ := -C.w k z - 2 * V z
  have heq (z : ℂ) : C.Φ k (z, 0, 0) - C.u k z = g z := by
    dsimp [Curve.Φ, fieldPhi, Curve.w, trialPot, g, V, v]
    ring
  have hv (p : Fin ep.nPl) (l : Fin ep.nSp) : LocallyIntegrable (v p l) := by
    cases he : ep.maps p k with
    | none => simpa [v, EP.image, he] using locallyIntegrable_potC hb hA hα (hball p l)
    | some f => simpa [v, EP.image, he] using f.locallyIntegrable_potC hb hA hα (hball p l)
  have hV : LocallyIntegrable V := by
    exact locallyIntegrable_finsetSum _ fun p _ =>
      (locallyIntegrable_finsetSum _ fun l _ => (hv p l).smul (ep.chargeR p l)).smul
        (ep.chargeR p k)
  have hg : LocallyIntegrable g := (hC.regular.integrable k).neg.sub (hV.smul (2 : ℝ))
  have hweak : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ z, g z * Δ ψ z = 0 := by
    intro ψ hψ hc
    have hd : Continuous (Δ ψ) := (hψ.of_le (by simp)).continuous_laplacian
    have hdc : HasCompactSupport (Δ ψ) := PotentialAux.laplacian_compact hc
    have hi (p : Fin ep.nPl) (l : Fin ep.nSp) : Integrable (fun z => v p l z * Δ ψ z) := by
      simpa only [smul_eq_mul] using (hv p l).integrable_smul_right_of_hasCompactSupport hd hdc
    have hterm (p : Fin ep.nPl) (l : Fin ep.nSp) :
        ∫ z, v p l z * Δ ψ z = 2 * Real.pi * ∫ a, ep.pull p k ψ a ∂(C.plane p l) := by
      cases he : ep.maps p k with
      | none => simpa [v, EP.image, EP.pull, he] using integral_potC_mul_laplacian hb hA hα (hball p l) ψ hψ hc
      | some f => simpa [v, EP.image, EP.pull, he] using f.integral_potC_mul_laplacian hb hA hα (hball p l) ψ hψ hc
    have hVi : ∫ z, V z * Δ ψ z = 2 * Real.pi * C.charge k ψ := by
      have his (p : Fin ep.nPl) : Integrable (fun z =>
          ∑ l, ep.chargeR p l * (v p l z * Δ ψ z)) :=
        integrable_finsetSum _ fun l _ => (hi p l).const_mul _
      have heV : (fun z => V z * Δ ψ z) = fun z =>
          ∑ p, ep.chargeR p k * ∑ l, ep.chargeR p l * (v p l z * Δ ψ z) := by
        funext z
        simp only [V, Finset.sum_mul, mul_assoc]
      rw [heV, integral_finsetSum _ (fun p _ => (his p).const_mul _)]
      simp_rw [integral_const_mul, integral_finsetSum _ (fun l _ => (hi _ l).const_mul _),
        integral_const_mul, hterm]
      simp only [Curve.charge, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro l hl
      ring
    have hw : Integrable (fun z => C.w k z * Δ ψ z) := by
      simpa only [smul_eq_mul] using
        (hC.regular.integrable k).integrable_smul_right_of_hasCompactSupport hd hdc
    have hvi : Integrable (fun z => V z * Δ ψ z) := by
      simpa only [smul_eq_mul] using hV.integrable_smul_right_of_hasCompactSupport hd hdc
    have heG : (fun z => g z * Δ ψ z) = fun z =>
        (-1 : ℝ) * (C.w k z * Δ ψ z) + (-2 : ℝ) * (V z * Δ ψ z) := by
      funext z; dsimp [g]; ring
    rw [heG, integral_add (hw.const_mul (-1)) (hvi.const_mul (-2)),
      integral_const_mul, integral_const_mul, hC.equations.gauss k ψ hψ hc, hVi]
    ring
  obtain ⟨P, hP⟩ := hC.regular.continuous k
  let Q : Finset ℂ := Finset.univ.biUnion fun p : Fin ep.nPl =>
    match ep.maps p k with
    | none => ∅
    | some f => f.poles
  refine ⟨P ∪ Q, ?_⟩
  intro z hz
  have hzP : z ∉ P := fun h => hz (Finset.mem_union_left Q h)
  have hzQ : z ∉ Q := fun h => hz (Finset.mem_union_right P h)
  have hcw : ContinuousAt (C.w k) z :=
    (hP z hzP).continuousAt (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hzP)
  have hcv (p : Fin ep.nPl) (l : Fin ep.nSp) : ContinuousAt (v p l) z := by
    dsimp [v, EP.image]
    cases he : ep.maps p k with
    | none => simpa only [he] using (BallMajA.continuous_potC (hball p l)).continuousAt (x := z)
    | some f =>
      have hzf : z ∉ f.poles := by
        intro h
        apply hzQ
        apply Finset.mem_biUnion.mpr
        exact ⟨p, Finset.mem_univ _, by simpa [he] using h⟩
      simpa only [he] using f.continuousAt_potC hb hA hα (hball p l) hzf
  have hcV : ContinuousAt V z := by
    exact tendsto_finsetSum _ fun p _ => continuousAt_const.mul
      (tendsto_finsetSum _ fun l _ => continuousAt_const.mul (hcv p l))
  have hcg : ContinuousAt g z := hcw.neg.sub (continuousAt_const.mul hcV)
  rw [heq]
  apply eq_of_weaklyHarmonic hg hweak ?_ hcg
  convert hC.equations.infinity k using 1
  funext z
  exact (heq z).symm

end CatalanCore.Uniform.Decay.Machine
#print axioms CatalanCore.Uniform.Decay.Machine.Curve.phi_sub_u_eq_aux
