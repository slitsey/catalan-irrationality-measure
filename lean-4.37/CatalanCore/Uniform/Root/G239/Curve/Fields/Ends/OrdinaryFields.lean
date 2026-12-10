module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Ordinary

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem ordinary_fields {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) :
    (MeetAt (1/2) e.uL (y 0) (y 2) ∧ PoleAt 0 e.uL (y 1) ∧ PoleAt 0 e.uL (y 3)) ∧
    (MeetAt (1/2) e.cb (y 0) (y 1) ∧ PoleAt 0 e.cb (y 2) ∧ PoleAt 0 e.cb (y 3)) ∧
    (MeetAt (1/2) e.s₁ (y 2) (y 3) ∧ PoleAt 0 e.s₁ (y 0) ∧ PoleAt 0 e.s₁ (y 1)) ∧
    (MeetAt (1/2) e.s₂ (y 2) (y 3) ∧ PoleAt 0 e.s₂ (y 0) ∧ PoleAt 0 e.s₂ (y 1)) ∧
    (MeetAt (1/2) e.m₁ (y 0) (y 2) ∧ PoleAt 0 e.m₁ (y 1) ∧ PoleAt 0 e.m₁ (y 3)) ∧
    (MeetAt (1/2) e.m₂ (y 0) (y 2) ∧ PoleAt 0 e.m₂ (y 1) ∧ PoleAt 0 e.m₂ (y 3)) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := e.order
  have hb (a : ℝ) (ha : a ∈ [e.uL,e.cb,e.s₁,e.s₂,e.m₁,e.m₂]) :
      ∃ r : ℂ, d.G r a = 0 ∧ d.Gy r a = 0 ∧ d.Gt r a ≠ 0 := by
    obtain ⟨r,hr,hy,hyy,ht⟩ := h.simple_ends a ha
    exact ⟨r,hr,hy,ht⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have he := ordinary_end h hy (L := e.uL - 1) (a := e.uL) (R := -1)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      0 1 (by exact fun x hx => hx.2) (by exact fun x hx => hx) 0 2 false
      (by simp [Ends.sheet,Equiv.swap_apply_def]) (by simp [Ends.sheet,Equiv.swap_apply_def])
      (by simp [Ends.sheet,Equiv.swap_apply_def]) (by simp [Ends.sheet,Equiv.swap_apply_def])
      (by intro q hqk hql; fin_cases q <;> simp_all [Ends.sheet,Equiv.swap_apply_def])
      (hb e.uL (by simp))
    exact ⟨he.1,he.2 1 (by decide) (by decide),he.2 3 (by decide) (by decide)⟩
  · have he := ordinary_end h hy (L := -1) (a := e.cb) (R := 0)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      2 3 (by exact fun x hx => hx) (by exact fun x hx => ⟨hx.1, by linarith [hx.2]⟩) 0 1 false
      (by simp [Ends.sheet,Equiv.swap_apply_def]) (by simp [Ends.sheet,Equiv.swap_apply_def])
      (by simp [Ends.sheet,Equiv.swap_apply_def]) (by simp [Ends.sheet,Equiv.swap_apply_def])
      (by intro q hqk hql; fin_cases q <;> simp_all [Ends.sheet,Equiv.swap_apply_def])
      (hb e.cb (by simp))
    exact ⟨he.1,he.2 2 (by decide) (by decide),he.2 3 (by decide) (by decide)⟩
  · have he := ordinary_end h hy (L := 0) (a := e.s₁) (R := e.s₂)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      3 4 (by exact fun x hx => ⟨by linarith [hx.1],hx.2⟩) (by exact fun x hx => hx) 2 3 false
      (by simp [Ends.sheet,Equiv.swap_apply_def]) (by simp [Ends.sheet,Equiv.swap_apply_def])
      (by simp [Ends.sheet,Equiv.swap_apply_def]) (by simp [Ends.sheet,Equiv.swap_apply_def])
      (by intro q hqk hql; fin_cases q <;> simp_all [Ends.sheet,Equiv.swap_apply_def])
      (hb e.s₁ (by simp))
    exact ⟨he.1,he.2 0 (by decide) (by decide),he.2 1 (by decide) (by decide)⟩
  · have he := ordinary_end h hy (L := e.s₁) (a := e.s₂) (R := 1)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      4 5 (by exact fun x hx => hx) (by exact fun x hx => hx) 2 3 true
      (by simp [Ends.sheet,Equiv.swap_apply_def]) (by simp [Ends.sheet,Equiv.swap_apply_def])
      (by simp [Ends.sheet,Equiv.swap_apply_def]) (by simp [Ends.sheet,Equiv.swap_apply_def])
      (by intro q hqk hql; fin_cases q <;> simp_all [Ends.sheet,Equiv.swap_apply_def])
      (hb e.s₂ (by simp))
    exact ⟨he.1,he.2 0 (by decide) (by decide),he.2 1 (by decide) (by decide)⟩
  · have he := ordinary_end h hy (L := 1) (a := e.m₁) (R := e.m₂)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      6 7 (by exact fun x hx => hx) (by exact fun x hx => hx) 0 2 false
      (by simp [Ends.sheet,Equiv.swap_apply_def]) (by simp [Ends.sheet,Equiv.swap_apply_def])
      (by simp [Ends.sheet,Equiv.swap_apply_def]) (by simp [Ends.sheet,Equiv.swap_apply_def])
      (by intro q hqk hql; fin_cases q <;> simp_all [Ends.sheet,Equiv.swap_apply_def])
      (hb e.m₁ (by simp))
    exact ⟨he.1,he.2 1 (by decide) (by decide),he.2 3 (by decide) (by decide)⟩
  · have he := ordinary_end h hy (L := e.m₁) (a := e.m₂) (R := e.m₂ + 1)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      7 8 (by exact fun x hx => hx) (by exact fun x hx => hx.1) 0 2 true
      (by simp [Ends.sheet,Equiv.swap_apply_def]) (by simp [Ends.sheet,Equiv.swap_apply_def])
      (by simp [Ends.sheet,Equiv.swap_apply_def]) (by simp [Ends.sheet,Equiv.swap_apply_def])
      (by intro q hqk hql; fin_cases q <;> simp_all [Ends.sheet,Equiv.swap_apply_def])
      (hb e.m₂ (by simp))
    exact ⟨he.1,he.2 1 (by decide) (by decide),he.2 3 (by decide) (by decide)⟩

#print axioms ordinary_fields

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
