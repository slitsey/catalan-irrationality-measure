module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.EndpointMultiplicity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem extreme_remaining_factors_ne (p : ℂ[X]) (A b : ℂ) (L : Fin 4 → ℂ)
    (hf : p=C A*∏ i, (X-C (L i))) (hs : p.derivative.derivative.eval b ≠ 0)
    (hreal : ∀ i, (L i).im=b.im) (v : ℝ) (hv : v ≠ 0)
    (hmin : ∀ i, v*b.re ≤ v*(L i).re)
    (h20 : v*(L 2).re ≤ v*(L 0).re)
    (k : Fin 4) (hk0 : k ≠ 0) (hk2 : k ≠ 2)
    (h0k : v*(L 0).re ≤ v*(L k).re) : L k ≠ b := by
  classical
  intro hk
  have he0 : L 0=b := by
    apply Complex.ext _ (hreal 0)
    have he : v*(L 0).re=v*b.re := le_antisymm (by simpa only [hk] using h0k) (hmin 0)
    exact mul_left_cancel₀ hv he
  have he2 : L 2=b := by
    apply Complex.ext _ (hreal 2)
    have he : v*(L 2).re=v*b.re := le_antisymm (by simpa only [he0] using h20) (hmin 2)
    exact mul_left_cancel₀ hv he
  have hsub : ({0,2,k} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun i => L i=b) := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [he0,he2,hk]
  have hc := Finset.card_le_card hsub
  have hb := factor_count_le_two p A b L hf hs
  have ht : ({0,2,k} : Finset (Fin 4)).card=3 := by
    simp [hk0,hk2,Ne.symm hk0,Ne.symm hk2]
  rw [ht] at hc
  omega

theorem simple_end_second_nonzero_at_double {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (a : ℝ) (ha : a ∈ [e.uL,e.cb,e.s₁,e.s₂,e.m₁,e.m₂])
    (b : ℂ) (hG : d.G b a=0) (hGy : d.Gy b a=0) : d.Gyy b a ≠ 0 := by
  obtain ⟨c,hc,hcy,hcyy,hct⟩ := h.simple_ends a ha
  have he : b=c := by
    by_contra hn
    exact simple_end_other_roots_simple h a ha c hc hcy hn hG hGy
  simpa only [he] using hcyy

#print axioms extreme_remaining_factors_ne

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
