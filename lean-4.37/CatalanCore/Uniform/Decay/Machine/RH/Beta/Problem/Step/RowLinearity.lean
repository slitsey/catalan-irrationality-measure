module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Unique

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open Filter Topology Bornology Set Matrix

theorem row_sub {p : Tuple} {t k : ℂ} {a b : Fin 4 → ℂ}
    {v w : ℂ → Fin 4 → ℂ} (hv : IsRow p t k a v) (hw : IsRow p t k b w) :
    IsRow p t k (a - b) (fun z => v z - w z) := by
  refine ⟨hv.holo.sub hw.holo, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx0 hx1 hx2
    obtain ⟨F,hF,hvF⟩ := hv.jump x hx0 hx1 hx2
    obtain ⟨G,hG,hwG⟩ := hw.jump x hx0 hx1 hx2
    refine ⟨fun z => F z - G z, hF.sub hG, ?_⟩
    filter_upwards [hvF,hwG] with z hz hz'
    constructor
    · intro hi
      rw [hz.1 hi,hz'.1 hi]
    · intro hi
      rw [Matrix.sub_vecMul, hz.2 hi, hz'.2 hi]
  · obtain ⟨C,hC⟩ := hv.zero
    obtain ⟨E,hE⟩ := hw.zero
    refine ⟨C+E, ?_⟩
    filter_upwards [hC,hE] with z hz hz' hi
    exact (norm_sub_le _ _).trans (add_le_add (hz hi) (hz' hi))
  · obtain ⟨C,hC⟩ := hv.one
    obtain ⟨E,hE⟩ := hw.one
    refine ⟨C+E, ?_⟩
    filter_upwards [hC,hE] with z hz hz' hi
    exact (norm_sub_le _ _).trans (add_le_add (hz hi) (hz' hi))
  · obtain ⟨C,hC⟩ := hv.neg_one
    obtain ⟨E,hE⟩ := hw.neg_one
    refine ⟨C+E, ?_⟩
    filter_upwards [hC,hE] with z hz hz' hi
    obtain ⟨h0,h1,h2,h3⟩ := hz hi
    obtain ⟨h0',h1',h2',h3'⟩ := hz' hi
    refine ⟨(norm_sub_le _ _).trans (add_le_add h0 h0'),
      (norm_sub_le _ _).trans (add_le_add h1 h1'), ?_,
      (norm_sub_le _ _).trans (add_le_add h3 h3')⟩
    exact (norm_sub_le _ _).trans (by simpa only [add_mul] using add_le_add h2 h2')
  · have hh := hv.infty.sub hw.infty
    have hf : (fun z => ![v z 0 / z ^ p.n, v z 1 / z, v z 2, v z 3 * z ^ p.n] -
        ![w z 0 / z ^ p.n, w z 1 / z, w z 2, w z 3 * z ^ p.n]) =
        (fun z => ![(v z - w z) 0 / z ^ p.n, (v z - w z) 1 / z,
          (v z - w z) 2, (v z - w z) 3 * z ^ p.n]) := by
      funext z i
      fin_cases i <;> simp [sub_div, sub_mul]
    rw [hf] at hh
    exact hh

theorem rows_equal {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    {a : Fin 4 → ℂ} {v w : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k a v) (hw : IsRow p t k a w) :
    ∀ z : ℂ, z.im ≠ 0 → v z = w z := by
  have hh := row_sub hv hw
  rw [sub_self] at hh
  intro z hz
  exact sub_eq_zero.mp (unique_row hp hD hh z hz)

#print axioms rows_equal
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
