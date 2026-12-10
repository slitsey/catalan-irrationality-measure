module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Bounds
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Infinity

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix Metric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitProof

/-- Locally uniform convergence survives extraction of a subsequence. -/
theorem locallyUniform_subseq {E : Type*} [UniformSpace E]
    {F : ℕ → ℂ → E} {f : ℂ → E} {U : Set ℂ}
    (hf : TendstoLocallyUniformlyOn F f atTop U) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoLocallyUniformlyOn (fun n => F (φ n)) f atTop U := by
  intro u hu x hx
  obtain ⟨t, ht, h⟩ := hf u hu x hx
  exact ⟨t, ht, hφ.tendsto_atTop.eventually h⟩

/-- A single subsequence gives Montel limits on all charts of a finite cover. -/
theorem montel_finite {ι E : Type*} [Finite ι] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [ProperSpace E] (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (F : ℕ → ι → ℂ → E) (hF : ∀ n i, DifferentiableOn ℂ (F n i) (U i))
    (hb : ∀ i, LocallyBounded (fun n => F n i) (U i)) :
    ∃ (φ : ℕ → ℕ) (g : ι → ℂ → E), StrictMono φ ∧
      (∀ i, DifferentiableOn ℂ (g i) (U i)) ∧
      ∀ i, TendstoLocallyUniformlyOn (fun n => F (φ n) i) (g i) atTop (U i) := by
  classical
  letI := Fintype.ofFinite ι
  have aux : ∀ s : Finset ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ s, ∃ g : ℂ → E, DifferentiableOn ℂ g (U i) ∧
        TendstoLocallyUniformlyOn (fun n => F (φ n) i) g atTop (U i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | @insert a s has ih =>
      obtain ⟨φ, hφ, hg⟩ := ih
      have hbφ : LocallyBounded (fun n => F (φ n) a) (U a) := by
        intro K hKU hK
        obtain ⟨C, hC⟩ := hb a K hKU hK
        exact ⟨C, fun n => hC (φ n)⟩
      obtain ⟨ψ, g, hψ, hgd, hgc⟩ := montel (hU a) (fun n => hF (φ n) a) hbφ
      refine ⟨φ ∘ ψ, hφ.comp hψ, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨g, hgd, hgc⟩
      · obtain ⟨g', hgd', hgc'⟩ := hg i hi
        exact ⟨g', hgd', locallyUniform_subseq hgc' hψ⟩
  obtain ⟨φ, hφ, hg⟩ := aux Finset.univ
  choose g hgd hgc using fun i => hg i (Finset.mem_univ i)
  exact ⟨φ, g, hφ, hgd, hgc⟩

/-- Locally uniform limits preserve the overlap equations. -/
theorem row_rel_of_tendsto {ι : Type} {c : Cover ι} {m : ℕ}
    {T : ℕ → Transition c m} {S : Transition c m}
    {a : ℕ → Fin m → ℂ} {h : ℕ → ι → ℂ → Fin m → ℂ}
    {g : ι → ℂ → Fin m → ℂ}
    (hh : ∀ n, (T n).IsRow (a n) (h n))
    (hT : ∀ i j, ∀ z ∈ c.U i ∩ c.U j,
      Tendsto (fun n => (T n).Q i j z) atTop (𝓝 (S.Q i j z)))
    (hg : ∀ i, TendstoLocallyUniformlyOn (fun n => h n i) (g i) atTop (c.U i)) :
    ∀ i j, ∀ z ∈ c.U i ∩ c.U j, g i z ᵥ* S.Q i j z = g j z := by
  intro i j z hz
  have hleft : Tendsto (fun n => h n i z ᵥ* (T n).Q i j z)
      atTop (𝓝 (g i z ᵥ* S.Q i j z)) := by
    apply tendsto_pi_nhds.mpr
    intro r
    change Tendsto (fun n => ∑ k : Fin m, h n i z k * (T n).Q i j z k r) atTop (𝓝 (∑ k : Fin m, g i z k * S.Q i j z k r))
    apply tendsto_finsetSum
    intro k _
    exact ((hg i).tendsto_at hz.1 |>.apply_nhds k).mul
      ((hT i j z hz).apply_nhds k |>.apply_nhds r)
  exact tendsto_nhds_unique hleft
    (((hg j).tendsto_at hz.2).congr' (Eventually.of_forall fun n =>
      (hh n).rel i j z hz |>.symm))

#print axioms montel_finite
#print axioms row_rel_of_tendsto

end CatalanCore.Uniform.Decay.Machine.RH.LimitProof


