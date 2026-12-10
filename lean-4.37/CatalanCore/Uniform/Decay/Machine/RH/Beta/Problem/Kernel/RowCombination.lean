module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.Representation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel
open Matrix Filter Topology Set Bornology

noncomputable def rowCombination (a : Fin 4 → ℂ) (Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ) :
    ℂ → Fin 4 → ℂ :=
  a 0 • (fun z => Y z 0) + a 1 • (fun z => Y z 1) +
    a 2 • (fun z => Y z 2) + a 3 • (fun z => Y z 3)

theorem rowCombination_eq_vecMul (a : Fin 4 → ℂ) (Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ) (z : ℂ) :
    rowCombination a Y z = a ᵥ* Y z := by
  funext c
  simp [rowCombination, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, add_assoc]

theorem isRow_rowCombination {p : Tuple} {t k : ℂ}
    {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y) (a : Fin 4 → ℂ) :
    IsRow p t k a (rowCombination a Y) := by
  have hl (r : Fin 4) : IsLocalRow p t k (fun z => Y z r) :=
    ⟨(hY r).holo, (hY r).jump, (hY r).zero, (hY r).one, (hY r).neg_one⟩
  have hlocal : IsLocalRow p t k (rowCombination a Y) :=
    ((((hl 0).smul (a 0)).add ((hl 1).smul (a 1))).add ((hl 2).smul (a 2))).add ((hl 3).smul (a 3))
  refine ⟨hlocal.holo, hlocal.jump, hlocal.zero, hlocal.one, hlocal.neg_one, ?_⟩
  have ht := ((((hY 0).infty.const_smul (a 0)).add ((hY 1).infty.const_smul (a 1))).add
    ((hY 2).infty.const_smul (a 2))).add ((hY 3).infty.const_smul (a 3))
  have ha : a 0 • Pi.single (0 : Fin 4) (1 : ℂ) + a 1 • Pi.single 1 1 +
      a 2 • Pi.single 2 1 + a 3 • Pi.single 3 1 = a := by
    funext i
    fin_cases i <;> simp
  rw [ha] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun z => by
    funext i
    fin_cases i <;> simp [rowCombination, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_div, add_mul, mul_div_assoc] <;> ring)

theorem row_eq_combination {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y)
    {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ} (hv : IsRow p t k a v)
    {z : ℂ} (hz : z.im ≠ 0) : v z = a ᵥ* Y z := by
  have hh := Step.rows_equal hp hD hv (isRow_rowCombination hY a) z hz
  exact hh.trans (rowCombination_eq_vecMul a Y z)

#print axioms row_eq_combination
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel

