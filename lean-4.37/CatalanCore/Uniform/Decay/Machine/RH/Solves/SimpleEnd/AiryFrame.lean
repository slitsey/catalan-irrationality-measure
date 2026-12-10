module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Embedding
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.JumpNeighborhood

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix Metric
open scoped Matrix.Norms.Operator

def placedAiry (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) (E D B : ℂ → Mat2)
    (R : ℂ → Mat) (f : ℂ → ℂ) (s : ℂ) (z : ℂ) : Mat :=
  place e (upperBlock E D f s z) (B z) * R z

theorem upperBlock_analytic {E D : ℂ → Mat2} {f : ℂ → ℂ} {x : ℂ}
    (hE : AnalyticAt ℂ E x) (hD : AnalyticAt ℂ D x) (hf : AnalyticAt ℂ f x) (s : ℂ) :
    AnalyticAt ℂ (upperBlock E D f s) x := by
  exact (hE.mul ((AiryProof.upper_differentiable.analyticAt _).comp (analyticAt_const.mul hf))).mul hD

theorem place_analytic (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) {A B : ℂ → Mat2} {x : ℂ}
    (hA : AnalyticAt ℂ A x) (hB : AnalyticAt ℂ B x) :
    AnalyticAt ℂ (fun z => place e (A z) (B z)) x := by
  obtain ⟨rA, hrA, hAb⟩ := hA.exists_ball_analyticOnNhd
  obtain ⟨rB, hrB, hBb⟩ := hB.exists_ball_analyticOnNhd
  have hd := place_differentiableOn e
    (hAb.differentiableOn.mono (show ball x rA ∩ ball x rB ⊆ ball x rA from inter_subset_left))
    (hBb.differentiableOn.mono (show ball x rA ∩ ball x rB ⊆ ball x rB from inter_subset_right))
  exact hd.analyticAt (inter_mem (ball_mem_nhds x hrA) (ball_mem_nhds x hrB))

theorem placedAiry_analytic (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2))
    {E D B : ℂ → Mat2} {R : ℂ → Mat} {f : ℂ → ℂ} {x : ℂ}
    (hE : AnalyticAt ℂ E x) (hD : AnalyticAt ℂ D x) (hf : AnalyticAt ℂ f x)
    (hB : AnalyticAt ℂ B x) (hR : AnalyticAt ℂ R x) (s : ℂ) :
    AnalyticAt ℂ (placedAiry e E D B R f s) x :=
  (place_analytic e (upperBlock_analytic hE hD hf s) hB).mul hR

theorem placedAiry_unit (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2))
    {E D B : ℂ → Mat2} {R : ℂ → Mat} {f : ℂ → ℂ} {s x : ℂ}
    (hE : IsUnit (E x)) (hD : IsUnit (D x)) (hB : IsUnit (B x)) (hR : IsUnit (R x)) :
    IsUnit (placedAiry e E D B R f s x) :=
  (place_unit e (block_unit hE hD).1 hB).mul hR

theorem placedAiry_exact (p : Beta.Tuple) (t k : ℂ) {x : ℝ}
    (hem : x ≠ -1) (he0 : x ≠ 0) (he1 : x ≠ 1)
    (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) {E D B : ℂ → Mat2} {R : ℂ → Mat} {f : ℂ → ℂ}
    (hE : AnalyticAt ℂ E x) (hD : AnalyticAt ℂ D x) (hf : AnalyticAt ℂ f x)
    (hB : AnalyticAt ℂ B x) (hR : AnalyticAt ℂ R x)
    (hEu : IsUnit (E x)) (hDu : IsUnit (D x)) (hBu : IsUnit (B x)) (hRu : IsUnit (R x)) (s : ℂ) :
    ∃ r > (0 : ℝ), ExactFrame (ball (x : ℂ) r) p t k
      (rawFrame (placedAiry e E D B R f s) (Beta.jump p t k x)) := by
  exact exact_frame_neighborhood p t k hem he0 he1
    (placedAiry_analytic e hE hD hf hB hR s) (placedAiry_unit e hEu hDu hBu hRu)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
