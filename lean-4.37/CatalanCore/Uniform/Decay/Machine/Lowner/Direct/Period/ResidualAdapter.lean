module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.CheckSound
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.NumericAdapter
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowPeriod
open Lowner.Numbers.Box
open CatalanCore.Uniform.Decay.CurveSign

/-- Residual backend contract, analogous to NumericSound but without signs,
component choices or target intervals. The dominator is uniform in the whole
certified coordinate box, restricted to its algebraic solutions. -/
def ResidualSound (cacheCheck : CertifiedRowData → Bool) (test : ResidualTest) : Prop :=
  ∀ (r : CertifiedRowData) (lo hi : Fin r.format.dimension → ℚ) (certificate : IntegralCertificate),
    cacheCheck r=true → r.format.algebraCheck lo hi=true → (∀ p∈r.format.geometry.heads,0<p.2) →
    test r lo hi certificate=true → ∃ M : ℝ,
      ∀ x,InBox r.lo r.hi x → InBox lo hi x → (∀ e∈r.format.geometry.characteristicRows,e.eval x=0) →
      ∀ s∈Set.Ioo (0:ℝ) 1,‖junctionIntegrand r.format x s‖ ≤ M

theorem residualSound_dominated (cacheCheck : CertifiedRowData → Bool)
    (test : ResidualTest) (hs : ResidualSound cacheCheck test)
    (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension)
    (hcache : cacheCheck r=true) (ctx : Context r hd) (hh : ∀ p∈r.format.geometry.heads,0<p.2)
    (hc : test r (imageLo r hd .wide) (imageHi r hd .wide) r.period.familyIntegral=true)
    (g : Path r) (hg : PathFits r g) : ∃ M : ℝ,∀ t s,s∈Set.Ioo (0:ℝ) 1 →
      ‖integrand r hd (Fin.cons t.val (g t)) s‖ ≤ M := by
  obtain ⟨M,hM⟩ := hs r _ _ _ hcache ctx.imageAlgebra hh hc
  refine ⟨M,fun t s hst => ?_⟩
  have hx := image_contains r hd .wide (SolveAux.Period.pack_inBox _ _ _ _ t.property (hg.2.1 t))
  exact hM _ (ctx.in_box (SolveAux.Period.pack_inBox _ _ _ _ t.property (hg.2.1 t))) hx (ctx.rows_zero _ (hg.2.2 t)) s hst

#print axioms residualSound_dominated
end CatalanCore.Uniform.Decay.Machine.Direct.RowPeriod
