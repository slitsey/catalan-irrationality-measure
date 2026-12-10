module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.SimpleRoot
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.RootCovering

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity
open Complex Filter Topology Set Polynomial Metric

/-- Local enumeration of a continuously varying separable quartic. -/
theorem quartic_family_local_enumeration {T : Type*} [TopologicalSpace T]
    (F : T → ℂ[X]) (hcoeff : ∀ i < 5, Continuous (fun t => (F t).coeff i))
    (hdeg : ∀ t, (F t).natDegree = 4) (hsep : ∀ t, (F t).Separable) (t₀ : T) :
    ∃ U : Set T, IsOpen U ∧ t₀ ∈ U ∧ ∃ f : Fin 4 → T → ℂ,
      (∀ i, ContinuousOn (f i) U) ∧ ∀ t ∈ U,
        Function.Injective (fun i => f i t) ∧ ∀ w : ℂ, (F t).eval w = 0 ↔ ∃ i, f i t = w := by
  classical
  have hp : ∀ t, F t ≠ 0 := fun t => (hsep t).ne_zero
  have hcard : (F t₀).roots.toFinset.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (hsep t₀)), IsAlgClosed.card_roots_eq_natDegree, hdeg]
  let E := (F t₀).roots.toFinset.equivFinOfCardEq hcard
  let r : Fin 4 → ℂ := fun i => E.symm i
  have hr : Function.Injective r := Subtype.val_injective.comp E.symm.injective
  have hroot (i : Fin 4) : (F t₀).eval (r i) = 0 :=
    (mem_roots (hp t₀)).mp (Multiset.mem_toFinset.mp (E.symm i).property)
  have hsimple (i : Fin 4) : (F t₀).derivative.eval (r i) ≠ 0 := by
    simpa only [Polynomial.eval₂_id] using (hsep t₀).eval₂_derivative_ne_zero (RingHom.id ℂ) (hroot i)
  choose f hf0 hfc huniq using fun i => continuous_simple_quartic_root F hcoeff hdeg (hroot i) (hsimple i)
  have hcont : ∀ᶠ t in 𝓝 t₀, ∀ i, ContinuousAt (f i) t :=
    eventually_all.mpr fun i => (hfc i).mono fun _ h => h.1
  have hroots : ∀ᶠ t in 𝓝 t₀, ∀ i, (F t).eval (f i t) = 0 :=
    eventually_all.mpr fun i => (hfc i).mono fun _ h => h.2
  have hInj : ∀ᶠ t in 𝓝 t₀, Function.Injective (fun i => f i t) := by
    simp only [Function.injective_iff_pairwise_ne, Pairwise, Function.onFun, eventually_all]
    intro i j hij
    have hci : ContinuousAt (f i) t₀ := (mem_of_mem_nhds (hfc i)).1
    have hcj : ContinuousAt (f j) t₀ := (mem_of_mem_nhds (hfc j)).1
    exact (hci.ne_iff_eventually_ne hcj).mp (by simpa only [hf0] using hr.ne hij)
  obtain ⟨U,hUsub,hU,h₀⟩ := mem_nhds_iff.mp (hcont.and (hroots.and hInj))
  refine ⟨U,hU,h₀,f,?_,?_⟩
  · intro i t ht
    exact ((hUsub ht).1 i).continuousWithinAt
  · intro t ht
    obtain ⟨hc, hroots, hinj⟩ := hUsub ht
    refine ⟨hinj,?_⟩
    let S : Finset ℂ := Finset.univ.image (fun i => f i t)
    have hS : S.card = 4 := by rw [Finset.card_image_of_injective _ hinj]; simp
    have hSn : ∀ w ∈ S, (F t).eval w = 0 := by
      intro w hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
      exact hroots i
    have heq := roots_eq_of_natDegree_le_card_of_ne_zero hSn (by rw [hdeg,hS]) (hp t)
    intro w
    change (F t).IsRoot w ↔ _
    rw [← mem_roots (hp t), heq]
    simp only [S, Finset.mem_val, Finset.mem_image, Finset.mem_univ, true_and]

/-- The simple root graph of a continuous quartic family is a four-sheeted covering. -/
theorem quartic_family_root_covering {T : Type*} [TopologicalSpace T]
    (F : T → ℂ[X]) (hcoeff : ∀ i < 5, Continuous (fun t => (F t).coeff i))
    (hdeg : ∀ t, (F t).natDegree = 4) (hsep : ∀ t, (F t).Separable) :
    IsCoveringMap (fun p : {p : T × ℂ // (F p.1).eval p.2 = 0} => p.val.1) := by
  intro t₀
  obtain ⟨U,hU,ht,f,hfc,hf⟩ := quartic_family_local_enumeration F hcoeff hdeg hsep t₀
  exact (Fields.Sheets.evenlyCovered_roots (fun t w => (F t).eval w = 0) hU ht f hfc hf).to_isEvenlyCovered_preimage

end CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity


