module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
@[expose] public section
set_option autoImplicit false
open CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

/-- The nominal row sign depends only on the parity class already carried by the model. -/
theorem nominal_sign (P : Parameters) (j : ℕ) (o : Offset P) :
    (-1 : ℂ) ^ (((Beta.nominal P j).n : ℤ) + (Beta.nominal P j).g + (Beta.nominal P j).C) =
      sign P o ⟨j % 2,Nat.mod_lt j (by norm_num)⟩ := by
  let S : ℕ := P.n0+P.g0+(P.n0+P.b0+P.q0+P.g0)
  have he (m : ℕ) : ((Beta.nominal P m).n : ℤ) + (Beta.nominal P m).g + (Beta.nominal P m).C =
      ((S*m : ℕ) : ℤ) := by
    simp [Beta.nominal,Parameters.n,Parameters.g,Parameters.C,Parameters.L,Parameters.b,Parameters.q,S]
    ring
  simp only [sign,he,zpow_natCast]
  apply neg_one_pow_congr
  simp only [Nat.even_iff,Nat.mul_mod,Nat.mod_mod]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
