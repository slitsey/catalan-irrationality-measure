module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Finite
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.FiniteFactory
open Lowner.Integrals
structure Equivalent (g f : FiniteFactors) : Prop where
  xi : g.ξ=f.ξ
  eta : g.η=f.η
  amplitude : g.A=f.A
  point : g.q=f.q
  atRoot : g.atRoot=f.atRoot
  atPole : g.atPole=f.atPole
  roots : g.roots.Perm f.roots
  poles : g.poles.Perm f.poles
namespace Equivalent
variable {g f : FiniteFactors} (H : Equivalent g f)
include H
theorem path (m : ℕ) (t : ℝ) : g.path m t=f.path m t := by
  simp only [FiniteFactors.path,H.xi,H.eta,H.point]
omit H in private theorem linearProduct_perm (rs ss : List ℝ) (hp : rs.Perm ss) (z : ℂ) :
    FiniteFactors.linearProduct rs z=FiniteFactors.linearProduct ss z :=
  (hp.map (fun r : ℝ => z-(r : ℂ))).prod_eq

theorem radicand (m : ℕ) (t : ℝ) : g.radicand m t=f.radicand m t := by
  simp only [FiniteFactors.radicand,H.amplitude,H.point,H.xi,H.eta,H.atRoot,H.path]
  rw [linearProduct_perm _ _ H.roots]
theorem denominator (m : ℕ) (t : ℝ) : g.denominator m t=f.denominator m t := by
  simp only [FiniteFactors.denominator,H.point,H.xi,H.eta,H.atPole,H.path]
  rw [linearProduct_perm _ _ H.poles]
theorem radical (m : ℕ) (t : ℝ) : g.radical m t=f.radical m t := by
  have hr : realRootProduct g.roots (f.path m t)=realRootProduct f.roots (f.path m t) :=
    (H.roots.map (fun r : ℝ => Complex.sqrt (f.path m t-(r : ℂ)))).prod_eq
  simp only [FiniteFactors.radical,H.amplitude,H.point,H.xi,H.eta,H.atRoot,H.path,hr]
theorem momentNumerator (k j : ℕ) (c : ℂ) (K : Polynomial ℂ) (t : ℝ) :
    (g.momentNumerator k j c K).eval (t : ℂ)=(f.momentNumerator k j c K).eval (t : ℂ) := by
  simp only [FiniteFactors.momentNumerator_eval,FiniteFactors.momentExponent,
    H.atRoot,H.atPole,H.xi,H.eta,H.point,H.path]
end Equivalent
end CatalanCore.Uniform.Decay.Machine.Direct.FiniteFactory

