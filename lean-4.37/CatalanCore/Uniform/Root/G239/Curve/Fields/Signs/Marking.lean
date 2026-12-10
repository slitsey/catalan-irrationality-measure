module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Boundary

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem AlgebraicData.marking_inequalities {P : Parameters} (hP : Admissible P) :
    0 < a1 P ∧ a1 P < beta P ∧ 0 < beta P ∧ b1 P < a3 P := by
  have hn : 0 < (P.n0 : ℝ) := by exact_mod_cast hP.1
  have hb : 0 < (P.b0 : ℝ) := by exact_mod_cast hP.2.1
  have hq : 0 < (P.q0 : ℝ) := by exact_mod_cast hP.2.2.1
  have hh : 0 < (P.h0 : ℝ) := by exact_mod_cast hP.2.2.2.1
  have hg : (2 : ℝ)*P.g0 < P.n0 := by exact_mod_cast hP.2.2.2.2
  have hg0 : 0 ≤ (P.g0 : ℝ) := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · unfold a1
    positivity
  · unfold a1 beta b1 b2
    apply (div_lt_iff₀ hn).mpr
    have he : (1+(P.b0 : ℝ)/P.n0+(P.q0 : ℝ)/P.n0)*(P.n0 : ℝ) = P.n0+P.b0+P.q0 := by
      field_simp
      <;> ring
    rw [he]
    linarith
  · unfold beta b1 b2
    positivity
  · unfold b1 a3
    apply (div_lt_div_iff_of_pos_right hn).mpr
    linarith

theorem marking_pair_injective {P : Parameters} (hP : Admissible P) :
    Function.Injective (fun k : Fin 4 =>
      ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k,
       (![-AlgebraicData.a3 P,-AlgebraicData.a3 P,0,-AlgebraicData.b1 P] : Fin 4 → ℝ) k)) := by
  obtain ⟨h1,hb,hb0,h3⟩ := AlgebraicData.marking_inequalities hP
  intro i j hij
  have hi := congrArg Prod.fst hij
  have hj := congrArg Prod.snd hij
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at hi hj; linarith)

theorem upperInfinity_neBot : NeBot (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) := by
  apply hasBasis_cobounded_norm.inf_principal_neBot_iff.mpr
  intro R hR
  refine ⟨((max R 0+1 : ℝ) : ℂ)*Complex.I, ?_, ?_⟩
  · change R ≤ ‖((max R 0+1 : ℝ) : ℂ)*Complex.I‖
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < max R 0+1)]
    linarith [le_max_left R 0]
  · change 0 < (((max R 0+1 : ℝ) : ℂ)*Complex.I).im
    simp
    positivity

theorem upperZero_neBot : NeBot (𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ)) := by
  let γ : ℝ → ℂ := fun t => (t : ℂ)*Complex.I
  have hc : Continuous γ := by fun_prop
  have hγ : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [γ,Complex.ofReal_zero,zero_mul] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hp : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓟 {z : ℂ | 0 < z.im}) := by
    apply tendsto_principal.mpr
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [γ] using ht
  have ht : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ) ⊓ 𝓟 {z : ℂ | 0 < z.im}) :=
    tendsto_inf.mpr ⟨hγ,hp⟩
  exact ht.neBot

theorem SheetFields.not_identically_equal {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    {i j : Fin 4} (hne : i ≠ j) : ¬(∀ z : ℂ, 0 < z.im → y i z = y j z) := by
  intro heq
  let A : Fin 4 → ℝ := ![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P]
  let B : Fin 4 → ℝ := ![-AlgebraicData.a3 P,-AlgebraicData.a3 P,0,-AlgebraicData.b1 P]
  have hinf : (fun z : ℂ => z*y i z) =ᶠ[cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}] (fun z => z*y j z) := by
    change ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}), z*y i z = z*y j z
    rw [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => congrArg (fun w : ℂ => z*w) (heq z hz))
  have hz : (fun z : ℂ => z*y i z) =ᶠ[𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ)] (fun z => z*y j z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact congrArg (fun w : ℂ => z*w) (heq z hz)
  haveI := upperInfinity_neBot
  haveI := upperZero_neBot
  have ha : (A i : ℂ) = (A j : ℂ) :=
    tendsto_nhds_unique (hy.mark_infty i) ((hy.mark_infty j).congr' hinf.symm)
  have hb : (B i : ℂ) = (B j : ℂ) :=
    tendsto_nhds_unique (hy.mark_zero i) ((hy.mark_zero j).congr' hz.symm)
  apply hne
  apply marking_pair_injective h.admissible
  exact Prod.ext (Complex.ofReal_inj.mp ha) (Complex.ofReal_inj.mp hb)

#print axioms SheetFields.not_identically_equal
end CatalanCore.Uniform.Root.G239.Curve


