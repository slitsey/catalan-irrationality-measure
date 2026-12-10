module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.PolynomialNodeData
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.RootExhaustion

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Filter Topology Set Complex Polynomial

theorem polynomialQuartic_analytic (c : Fin 5 → ℂ[X]) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => (quarticFamily c v.1).eval v.2) p := by
  have ha (k : Fin 5) : AnalyticAt ℂ (fun v : ℂ × ℂ => (c k).eval v.1) p :=
    ((c k).differentiable.analyticAt p.1).comp analyticAt_fst
  simp only [quarticFamily_eval]
  exact ((((ha 4).mul (analyticAt_snd.pow 4)).add
    ((ha 3).mul (analyticAt_snd.pow 3))).add
    ((ha 2).mul (analyticAt_snd.pow 2))).add
    ((ha 1).mul analyticAt_snd) |>.add (ha 0)

theorem polynomialQuartic_local_root (c : Fin 5 → ℂ[X]) {z y : ℂ}
    (hy : (quarticFamily c z).eval y=0)
    (hs : (quarticFamily c z).derivative.eval y ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧ f z=y ∧
      (∀ᶠ t in 𝓝 z, (quarticFamily c t).eval (f t)=0) ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 (z,y), (quarticFamily c v.1).eval v.2=0 ↔ f v.1=v.2 := by
  apply exists_analytic_root (polynomialQuartic_analytic c (z,y)) hy
  simpa only [Polynomial.deriv] using hs

theorem polynomial_four_roots_exhaust (p : ℂ[X]) (r : Fin 4 → ℂ)
    (hd : p.natDegree=4) (hi : Function.Injective r)
    (hr : ∀ i, p.eval (r i)=0) : ∀ y : ℂ, p.eval y=0 ↔ ∃ i, r i=y := by
  classical
  let S : Finset ℂ := Finset.univ.image r
  have hS : S.card=4 := by rw [Finset.card_image_of_injective _ hi]; simp
  have hSn : ∀ y ∈ S, p.eval y=0 := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact hr i
  have hp : p ≠ 0 := by intro he; rw [he,natDegree_zero] at hd; norm_num at hd
  have heq := roots_eq_of_natDegree_le_card_of_ne_zero hSn (by rw [hd,hS]) hp
  intro y
  change p.IsRoot y ↔ _
  rw [← mem_roots hp,heq]
  simp only [S,Finset.mem_val,Finset.mem_image,Finset.mem_univ,true_and]

theorem polynomialQuartic_node_sections (c : Fin 5 → ℂ[X]) {y a b : ℂ}
    (h : AlgebraicData.OrdinaryLocalNode (quarticFamily c) y 0)
    (ha : (quarticFamily c 0).eval a=0) (has : (quarticFamily c 0).derivative.eval a ≠ 0)
    (hb : (quarticFamily c 0).eval b=0) (hbs : (quarticFamily c 0).derivative.eval b ≠ 0)
    (hay : a ≠ y) (hby : b ≠ y) (hab : a ≠ b) :
    ∃ f : Fin 4 → ℂ → ℂ, (∀ i, AnalyticAt ℂ (f i) 0) ∧
      f 0 0=y ∧ f 1 0=a ∧ f 2 0=b ∧ f 3 0=y ∧
      deriv (f 0) 0 ≠ deriv (f 3) 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, (quarticFamily c t).eval (f i t)=0) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), Function.Injective (fun i => f i t) := by
  obtain ⟨f,g,hfa,hga,hf0,hg0,hfg,hfr⟩ := polynomial_node_branches_of_ordinary c h
  obtain ⟨F,hFa,hF0,hFr,_⟩ := polynomialQuartic_local_root c ha has
  obtain ⟨G,hGa,hG0,hGr,_⟩ := polynomialQuartic_local_root c hb hbs
  let r : Fin 4 → ℂ → ℂ := ![f,F,G,g]
  refine ⟨r,?_,hf0,hF0,hG0,hg0,hfg,?_,?_⟩
  · intro i
    fin_cases i
    · exact hfa
    · exact hFa
    · exact hGa
    · exact hga
  · filter_upwards [hfr,hFr,hGr] with t ht hF hG
    intro i
    fin_cases i
    · simpa [r] using ht.1
    · exact hF
    · exact hG
    · simpa [r] using ht.2
  · have h01 : ∀ᶠ t in 𝓝 (0 : ℂ), f t ≠ F t :=
      (hfa.continuousAt.ne_iff_eventually_ne hFa.continuousAt).mp (by simpa only [hf0,hF0] using hay.symm)
    have h02 : ∀ᶠ t in 𝓝 (0 : ℂ), f t ≠ G t :=
      (hfa.continuousAt.ne_iff_eventually_ne hGa.continuousAt).mp (by simpa only [hf0,hG0] using hby.symm)
    have h12 : ∀ᶠ t in 𝓝 (0 : ℂ), F t ≠ G t :=
      (hFa.continuousAt.ne_iff_eventually_ne hGa.continuousAt).mp (by simpa only [hF0,hG0] using hab)
    have h13 : ∀ᶠ t in 𝓝 (0 : ℂ), F t ≠ g t :=
      (hFa.continuousAt.ne_iff_eventually_ne hga.continuousAt).mp (by simpa only [hF0,hg0] using hay)
    have h23 : ∀ᶠ t in 𝓝 (0 : ℂ), G t ≠ g t :=
      (hGa.continuousAt.ne_iff_eventually_ne hga.continuousAt).mp (by simpa only [hG0,hg0] using hby)
    have h03 := analytic_distinct_derivatives hfa hga hfg
    filter_upwards [h01.filter_mono nhdsWithin_le_nhds,h02.filter_mono nhdsWithin_le_nhds,
      h12.filter_mono nhdsWithin_le_nhds,h13.filter_mono nhdsWithin_le_nhds,
      h23.filter_mono nhdsWithin_le_nhds,h03] with t ht01 ht02 ht12 ht13 ht23 ht03
    intro i j heq
    fin_cases i <;> fin_cases j <;> simp_all [r]

#print axioms polynomialQuartic_node_sections

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
