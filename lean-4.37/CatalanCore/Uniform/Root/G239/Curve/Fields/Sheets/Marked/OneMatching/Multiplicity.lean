module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.EndpointMultiplicity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Polynomial

theorem three_equal_factors_false {p : ℂ[X]} {A b : ℂ} (L : Fin 4 → ℂ)
    (hf : p=C A*∏ k : Fin 4, (X-C (L k)))
    (hs : p.derivative.derivative.eval b ≠ 0)
    (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : L i=b) (hj : L j=b) (hk : L k=b) : False := by
  classical
  have hle := factor_count_le_two p A b L hf hs
  have hsub : ({i,j,k} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun l => L l=b) := by
    intro l hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl|rfl|rfl <;> simp [hi,hj,hk]
  have hn := Finset.card_le_card hsub
  have ht : ({i,j,k} : Finset (Fin 4)).card=3 := by simp [hij,hik,hjk]
  omega

#print axioms three_equal_factors_false

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
