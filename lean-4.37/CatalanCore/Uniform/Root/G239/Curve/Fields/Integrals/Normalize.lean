module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Primitive

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

noncomputable def normalizationConstants (A B C : ℝ) : Fin 4 → ℝ :=
  let t := -(A+B+2*C)/4
  ![t,t+A,t+C,t+C+B]

 theorem normalizationConstants_sum (A B C : ℝ) : ∑ k, normalizationConstants A B C k=0 := by
  simp [normalizationConstants,Fin.sum_univ_succ]
  <;> ring

 theorem normalize_integrals {P : Parameters} {e : Ends} {y : Fin 4 → ℂ → ℂ}
    {g : Fin 4 → ℂ → ℂ} {l : Fin 4 → ℝ}
    (hc : ∀ k, ContinuousOn (g k) {z : ℂ | 0 ≤ z.im})
    (hd : ∀ k z, 0 < z.im → HasDerivAt (g k) (correctedSheet P y k z) z)
    (hi : ∀ k, Tendsto (fun z => g k z-(![1,0,0,-1] : Fin 4 → ℂ) k*Complex.log z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 (l k : ℂ)))
    (hs : ∀ z : ℂ, 0 ≤ z.im → ∑ k, g k z=0) :
    ∃ g' l', IntegralFields P e y g' l' := by
  let A := (g 0 e.cb-g 1 e.cb).re
  let B := (g 2 e.s₁-g 3 e.s₁).re+P.b0/P.n0*Real.log e.s₁+P.q0/P.n0*Real.log (1-e.s₁)
  let C := (g 0 e.uL-g 2 e.uL).re-P.g0/P.n0*Real.log ‖Beta.z₂ e.uL‖+
    P.h0/P.n0*Real.log |1-1/e.uL|-(P.n0+P.b0+P.q0+P.g0)/P.n0*Real.log |e.uL|
  let c := normalizationConstants A B C
  let g' : Fin 4 → ℂ → ℂ := fun k z => g k z+(c k : ℂ)
  let l' : Fin 4 → ℝ := fun k => l k+c k
  have h01 : c 0-c 1 = -A := by dsimp [c,normalizationConstants]; ring
  have h23 : c 2-c 3 = -B := by dsimp [c,normalizationConstants]; ring
  have h02 : c 0-c 2 = -C := by dsimp [c,normalizationConstants]; ring
  refine ⟨g',l',?_⟩
  constructor
  · intro k
    exact (hc k).add continuousOn_const
  · intro k z hz
    simpa only [add_zero,correctedSheet] using (hd k z hz).add_const (c k : ℂ)
  · intro k
    have he : (fun z => g' k z-(![1,0,0,-1] : Fin 4 → ℂ) k*Complex.log z)=
        (fun z => (g k z-(![1,0,0,-1] : Fin 4 → ℂ) k*Complex.log z)+(c k : ℂ)) := by
      funext z; dsimp [g']; ring
    rw [he]
    simpa only [l',Complex.ofReal_add] using (hi k).add_const (c k : ℂ)
  · intro z hz
    change (∑ k, (g k z+(c k : ℂ)))=0
    rw [Finset.sum_add_distrib,hs z hz]
    have hcs : ∑ k, (c k : ℂ)=0 := by
      rw [← Complex.ofReal_sum,normalizationConstants_sum]
      rfl
    rw [hcs,zero_add]
  · change (g 0 e.cb+(c 0 : ℂ)-(g 1 e.cb+(c 1 : ℂ))).re=0
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
    dsimp [A] at h01

    linarith
  · change (g 2 e.s₁+(c 2 : ℂ)-(g 3 e.s₁+(c 3 : ℂ))).re+
      P.b0/P.n0*Real.log e.s₁+P.q0/P.n0*Real.log (1-e.s₁)=0
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
    dsimp [B] at h23

    linarith
  · change (g 0 e.uL+(c 0 : ℂ)-(g 2 e.uL+(c 2 : ℂ))).re-
      P.g0/P.n0*Real.log ‖Beta.z₂ e.uL‖+P.h0/P.n0*Real.log |1-1/e.uL|-
      (P.n0+P.b0+P.q0+P.g0)/P.n0*Real.log |e.uL|=0
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
    dsimp [C] at h02

    linarith

#print axioms normalize_integrals
end CatalanCore.Uniform.Root.G239.Curve
