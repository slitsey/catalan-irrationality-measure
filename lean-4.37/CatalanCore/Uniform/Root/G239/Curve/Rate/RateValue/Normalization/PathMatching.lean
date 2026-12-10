module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.MarkedEnumeration
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.PathGeometry
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.FiniteMatching
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Filter Topology Set Complex
open NodePairing

theorem rate_path_match_of_eventual {l : Filter ℝ} [NeBot l]
    (t : NodeParameter) (r : Fin 4 → ℂ → ℂ) (hr : MarkedEnumeration (familyData t) r)
    (k : Fin 4) (a : ℝ) (p : ℕ) (v : ℝ → ℂ)
    (hv : ContinuousOn v (Ioo (0:ℝ) 1))
    (hroot : ∀ s∈Ioo (0:ℝ) 1,(familyData t).G (v s) (infinityPath a (5/4) p s)=0)
    (hn : ∀ s∈Ioo (0:ℝ) 1,infinityPath a (5/4) p s≠(familyData t).w)
    (hmem : ∀ᶠ s in l,s∈Ioo (0:ℝ) 1)
    (heq : (fun s => r k (infinityPath a (5/4) p s))=ᶠ[l] v) :
    ∀ s∈Ioo (0:ℝ) 1,r k (infinityPath a (5/4) p s)=v s := by
  obtain ⟨s,hs,he⟩:=(hmem.and heq).exists
  let T:=Ioo (0:ℝ) 1
  letI : PreconnectedSpace T:=Subtype.preconnectedSpace isPreconnected_Ioo
  have hγ : Continuous (fun s:T => infinityPath a (5/4) p s) :=
    continuousOn_iff_continuous_domRestrict.mp (infinityPath_continuousOn a (5/4) p)
  have hvc : Continuous (fun s:T => v s) := continuousOn_iff_continuous_domRestrict.mp hv
  have hall:=marked_path_identification (familyData t) r hr.analytic hr.quartic hr.injective
    (fun s:T => infinityPath a (5/4) p s) hγ (fun s => infinityPath_upper a (by norm_num) p s.property)
    (fun s => hn s s.property) (fun s:T => v s) hvc (fun s => hroot s s.property)
    k ⟨s,hs⟩ he.symm
  intro s hs
  exact (hall ⟨s,hs⟩).symm

theorem rate_infinity_path_match (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : MarkedEnumeration (familyData t) r) (j : Fin 2) (a : ℝ) (p : ℕ) (hp : 0<p)
    (v : ℝ → ℂ) (hv : ContinuousOn v (Ioo (0:ℝ) 1))
    (hroot : ∀ s∈Ioo (0:ℝ) 1,(familyData t).G (v s) (infinityPath a (5/4) p s)=0)
    (hn : ∀ s∈Ioo (0:ℝ) 1,infinityPath a (5/4) p s≠(familyData t).w)
    (hlim : Tendsto (fun s => infinityPath a (5/4) p s*v s) (𝓝[>] (0:ℝ))
      (𝓝 (if j=0 then -(AlgebraicData.a1 CatalanCore.GNV.g239:ℂ) else 0))) :
    let k : Fin 4:=if j=0 then 0 else 2
    ∀ s∈Ioo (0:ℝ) 1,r k (infinityPath a (5/4) p s)=v s := by
  dsimp only
  let k : Fin 4:=if j=0 then 0 else 2
  let c : ℂ:=if j=0 then -(AlgebraicData.a1 CatalanCore.GNV.g239:ℂ) else 0
  let γ:=infinityPath a (5/4) p
  have hc : ((![-AlgebraicData.a1 CatalanCore.GNV.g239,-AlgebraicData.beta CatalanCore.GNV.g239,
      0,-AlgebraicData.beta CatalanCore.GNV.g239]:Fin 4→ℝ) k:ℂ)=c := by fin_cases j <;> norm_num [k,c]
  have ht:=infinityPath_tendsto_open_infty a (by norm_num : (0:ℝ)<5/4) hp
  have hx : Tendsto (fun s => γ s*r k (γ s)) (𝓝[>] (0:ℝ)) (𝓝 c) := by
    simpa only [γ,Function.comp_def,hc] using (hr.infinity k).comp ht
  have hi : ∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),s∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsGT (by norm_num)
  have he:=match_infinity_residue (familyData t) γ (fun s => r k (γ s)) v c
    (Filter.tendsto_inv₀_cobounded.comp (tendsto_inf.mp ht).1) hx hlim
    (infinity_simple_residue (familyData t) j)
    (by filter_upwards [hi] with s hs; exact hr.quartic k (γ s) (infinityPath_upper a (by norm_num) p hs))
    (by filter_upwards [hi] with s hs; exact hroot s hs)
    (by
      filter_upwards [hi] with s hs
      intro hz
      have hh:=infinityPath_upper a (by norm_num : (0:ℝ)<5/4) p hs
      change 0<(γ s).im at hh
      rw [hz,Complex.zero_im] at hh
      exact lt_irrefl _ hh)
  exact rate_path_match_of_eventual t r hr k a p v hv hroot hn hi he

theorem rate_finite_path_match (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : MarkedEnumeration (familyData t) r) (b : Bool) (j : Fin 2) (p : ℕ) (hp : 0<p)
    (v : ℝ → ℂ) (hv : ContinuousOn v (Ioo (0:ℝ) 1))
    (hroot : ∀ s∈Ioo (0:ℝ) 1,(familyData t).G (v s)
      (infinityPath (if b then 1 else 0) (5/4) p s)=0)
    (hlim : Tendsto (fun s => (infinityPath (if b then 1 else 0) (5/4) p s-
      Fields.Sheets.Marked.finitePole b)*v s) (𝓝[<] (1:ℝ))
      (𝓝 (if j=0 then 0 else -(if b then (AlgebraicData.b2 CatalanCore.GNV.g239:ℂ)
        else (AlgebraicData.b1 CatalanCore.GNV.g239:ℂ)))))
    (hsimple : let c : ℂ := if j=0 then 0 else -(if b then (AlgebraicData.b2 CatalanCore.GNV.g239:ℂ)
      else (AlgebraicData.b1 CatalanCore.GNV.g239:ℂ))
      let A := rateFiniteCoefficients (familyData t) b (Fields.Sheets.Marked.finitePole b)
      A 1+2*A 2*c+3*A 3*c^2+4*A 4*c^3≠0) :
    let k : Fin 4:=if j=0 then 2 else 3
    ∀ s∈Ioo (0:ℝ) 1,r k (infinityPath (if b then 1 else 0) (5/4) p s)=v s := by
  dsimp only
  let k : Fin 4:=if j=0 then 2 else 3
  let a : ℝ:=if b then 1 else 0
  let c : ℂ:=if j=0 then 0 else -(if b then (AlgebraicData.b2 CatalanCore.GNV.g239:ℂ)
    else (AlgebraicData.b1 CatalanCore.GNV.g239:ℂ))
  let γ:=infinityPath a (5/4) p
  have ht:=infinityPath_tendsto_open_end a (by norm_num : (0:ℝ)<5/4) hp
  have ht' : Tendsto γ (𝓝[<] (1:ℝ))
      (𝓝[{z:ℂ | 0<z.im}] (Fields.Sheets.Marked.finitePole b)) := by
    cases b <;> simpa [γ,a,Fields.Sheets.Marked.finitePole] using ht
  have hmark : Tendsto (fun z:ℂ => (z-Fields.Sheets.Marked.finitePole b)*r k z)
      (𝓝[{z:ℂ | 0<z.im}] (Fields.Sheets.Marked.finitePole b)) (𝓝 c) := by
    cases b
    · fin_cases j <;> simpa [k,c,Fields.Sheets.Marked.finitePole] using hr.zero k
    · fin_cases j <;> simpa [k,c,Fields.Sheets.Marked.finitePole] using hr.one k
  have hx : Tendsto (fun s => (γ s-Fields.Sheets.Marked.finitePole b)*r k (γ s))
      (𝓝[<] (1:ℝ)) (𝓝 c) := by simpa only [Function.comp_def] using hmark.comp ht'
  have hi : ∀ᶠ s:ℝ in 𝓝[<] (1:ℝ),s∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT (by norm_num)
  have him : (Fields.Sheets.Marked.finitePole b).im=0 := by cases b <;> simp [Fields.Sheets.Marked.finitePole]
  have he:=rate_match_finite_residue (familyData t) b γ (fun s => r k (γ s)) v c
    (tendsto_inf.mp ht').1 hx hlim hsimple
    (by filter_upwards [hi] with s hs; exact hr.quartic k (γ s) (infinityPath_upper a (by norm_num) p hs))
    (by filter_upwards [hi] with s hs; exact hroot s hs)
    (by
      filter_upwards [hi] with s hs
      intro hzero
      have hh:=infinityPath_upper a (by norm_num : (0:ℝ)<5/4) p hs
      change 0<(γ s).im at hh
      rw [hzero,him] at hh
      exact lt_irrefl _ hh)
  have ha : 0≤a := by cases b <;> norm_num [a]
  exact rate_path_match_of_eventual t r hr k a p v hv hroot
    (fun s _ => infinityPath_ne_node t a (5/4) ha p s) hi he

#print axioms rate_path_match_of_eventual
#print axioms rate_infinity_path_match
#print axioms rate_finite_path_match
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals


