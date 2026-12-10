module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ModelType
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ModelContinuity
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RawExact
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.InverseLimit
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric Matrix Bornology CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem EndDisc.local_of_matching {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) {δ : ℝ} {D : Lenses}
    (F : ℕ → ℂ → ℂ → Offset P → ℂ → Mat) (start : ℕ)
    (hExact : ∀ j ≥ start, ∀ t : ℂ, ‖t‖ = 1 → ∀ χ : ℂ, ‖χ‖ ≤ Real.exp (-δ*j) →
      ∀ o : Offset P, ExactFrame (ball (endpointCentre C k : ℂ) B.radius) (Beta.tuple P j o) t χ (F j t χ o))
    (hMatch : ∀ K : Set ℂ, IsCompact K → K ⊆ ball (endpointCentre C k : ℂ) B.radius \ marked C →
      ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ χ : ℂ, ‖χ‖ ≤ Real.exp (-δ*j) →
      ∀ o z, z ∈ K → z.im ≠ 0 →
      ‖normalizedFrame P C D F j t χ o z-
        physicalModel P k E.f (gapPhase C j) t o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ z‖ ≤ ε) :
    Nonempty (Local P C δ D (ball (endpointCentre C k : ℂ) B.radius)) := by
  have hInf : ball (endpointCentre C k : ℂ) B.radius ∉ cobounded ℂ := by
    intro h
    have hc := isBounded_def.mp (isBounded_ball (x := (endpointCentre C k : ℂ)) (r := B.radius))
    have he : (∅ : Set ℂ) ∈ cobounded ℂ := by simpa only [inter_compl_self] using inter_mem h hc
    exact Filter.empty_notMem (cobounded ℂ) he
  have hInv : ∀ K : Set ℂ, IsCompact K → K ⊆ ball (endpointCentre C k : ℂ) B.radius \ marked C →
      ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ χ : ℂ, ‖χ‖ ≤ Real.exp (-δ*j) →
      ∀ o z, z ∈ K → z.im ≠ 0 →
      ‖(normalizedFrame P C D F j t χ o z)⁻¹-
        (physicalModel P k E.f (gapPhase C j) t o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ z)⁻¹‖ ≤ ε := by
    intro K hK hKU ε hε
    obtain ⟨A,hA,hAb⟩ := B.model_bounded hK hKU
    let Valid (j : ℕ) (p : (ℂ × ℂ) × Offset P) := ‖p.1.1‖ = 1 ∧ ‖p.1.2‖ ≤ Real.exp (-δ*j)
    let N (j : ℕ) (p : (ℂ × ℂ) × Offset P) z := normalizedFrame P C D F j p.1.1 p.1.2 p.2 z
    let M (j : ℕ) (p : (ℂ × ℂ) × Offset P) z :=
      physicalModel P k E.f (gapPhase C j) p.1.1 p.2 ⟨j%2,Nat.mod_lt j (by norm_num)⟩ z
    have hNu : ∀ᶠ j : ℕ in atTop, ∀ p, Valid j p → ∀ z ∈ {z ∈ K | z.im ≠ 0}, IsUnit (N j p z) := by
      filter_upwards [eventually_ge_atTop start] with j hj p hp z hz
      exact (((hExact j hj p.1.1 hp.1 p.1.2 hp.2 p.2).unit z (hKU hz.1).1 hz.2).mul
        (lensMatrix_unit P D j p.1.1 p.1.2 p.2 z)).mul (matrix_inverse_unit (outer_unit C j z))
    have hMu : ∀ j p, Valid j p → ∀ z ∈ {z ∈ K | z.im ≠ 0}, IsUnit (M j p z) :=
      fun j p hp z hz => B.model_unit (gapPhase_norm C j) hp.1 p.2 _ (hKU hz.1).1 hz.2
    have hMi : ∀ j p, Valid j p → ∀ z ∈ {z ∈ K | z.im ≠ 0}, ‖(M j p z)⁻¹‖ ≤ A :=
      fun j p hp z hz => (hAb (gapPhase C j) p.1.1 (gapPhase_norm C j) hp.1 p.2 _ z hz.1 hz.2).2
    have hLim : ∀ η > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ p, Valid j p → ∀ z ∈ {z ∈ K | z.im ≠ 0},
        ‖N j p z-M j p z‖ ≤ η := by
      intro η hη
      filter_upwards [hMatch K hK hKU η hη] with j hj p hp z hz
      exact hj p.1.1 hp.1 p.1.2 hp.2 p.2 z hz.1 hz.2
    filter_upwards [moving_inverse_limit hA.le hNu hMu hMi hLim ε hε] with j hj t ht χ hχ o z hz him
    exact hj ((t,χ),o) ⟨ht,hχ⟩ z ⟨hz,him⟩
  refine ⟨{
    open_set := isOpen_ball
    F := F
    M := physicalModel P k E.f
    start := start
    unit := fun j hj t ht χ hχ o z hz him => (hExact j hj t ht χ hχ o).unit z hz him
    holomorphic := fun j hj t ht χ hχ o => (hExact j hj t ht χ hχ o).holo
    exact := fun j hj t ht χ hχ V hV hVU o v hv => (hExact j hj t ht χ hχ o).quotient hV hVU hv
    converse := fun j hj t ht χ hχ V hV hVU o h hh => (hExact j hj t ht χ hχ o).multiply hV hVU hh
    marked_bound := ?_
    model_unit := fun _ _ hκ ht o parity z hz him => B.model_unit hκ ht o parity hz him
    model_holo := fun κ _ _ ht o parity => B.model_holo κ ht o parity
    model_type := fun _ _ hκ ht o parity r => B.model_type hκ ht o parity r
    model_bounded := fun _ hK hKU => B.model_bounded hK hKU
    model_continuous := fun _ hK hKU _ _ hκ ht _ hε => B.model_continuous hK hKU hκ ht hε
    normalization := fun h => False.elim (hInf h)
    model_normalization := fun h => False.elim (hInf h)
    limit := hMatch
    inverse_limit := hInv }⟩
  constructor
  · intro p hp
    fin_cases p
    · have hp0 : (0 : ℂ) ∈ ball (endpointCentre C k : ℂ) B.radius := by
        simpa only [Fin.val_mk,Nat.cast_zero] using hp
      exact False.elim ((B.phases 0 hp0).singular_ne.2.1 rfl)
    · have hp1 : (1 : ℂ) ∈ ball (endpointCentre C k : ℂ) B.radius := by
        simpa only [Fin.val_mk,Nat.cast_one] using hp
      exact False.elim ((B.phases 1 hp1).singular_ne.2.2 rfl)
  · exact fun h => False.elim (hInf h)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
