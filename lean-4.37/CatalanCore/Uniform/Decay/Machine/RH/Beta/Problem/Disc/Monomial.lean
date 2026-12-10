module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.ClosedPrimitive

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex

noncomputable def monomial (k : ℤ) (z : ℂ) : ℂ := z^k / root z

theorem monomialPrimitive_hasDerivAt (k : ℤ) {z : ℂ} (hz : z ∈ rootDomain) (hn : z ≠ 0) :
    HasDerivAt (fun z : ℂ => z^(k+1)*root z)
      (((k+1:ℤ):ℂ)*monomial k z - ((k+2:ℤ):ℂ)*monomial (k+2) z) z := by
  have h := (hasDerivAt_zpow (k+1) z (Or.inl hn)).mul (root_hasDerivAt hz)
  have h1 : z^(k+1) = z^k*z := by rw [zpow_add₀ hn]; simp
  have h2 : z^(k+2) = z^k*z^2 := by rw [zpow_add₀ hn]; simp
  convert h using 1
  dsimp [monomial]
  simp only [add_sub_cancel_right, h1, h2]
  push_cast
  field_simp [root_ne_zero hz]
  rw [root_sq]
  ring

theorem monomial_continuousOn (k : ℤ) :
    ContinuousOn (monomial k) (rootDomain \ {0}) := by
  apply ContinuousOn.div
  · exact continuousOn_id.zpow₀ k (fun z hz => Or.inl (by simpa using hz.2))
  · exact root_continuousOn.mono (fun _ hz => hz.1)
  · intro z hz; exact root_ne_zero hz.1

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
