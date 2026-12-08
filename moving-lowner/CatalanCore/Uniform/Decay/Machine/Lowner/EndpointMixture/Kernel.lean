module
public import CatalanCore.Uniform.Decay.Machine.Lowner.EndpointContour
public import CatalanCore.Uniform.Decay.Machine.Lowner.AtomMixture
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.EndpointMixture
open MeasureTheory Filter
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas
open scoped ENNReal BigOperators Classical

noncomputable def kernel (k : ℕ) (w : Site → ℝ) (S : Finset Site) : (Fin k → Site) → ℝ≥0∞ :=
  fun u=>ENNReal.ofReal (unitGasTerm Prod.fst (fun _=>1) w S u)

 theorem measurable_kernel (k : ℕ) (w : Site → ℝ) (S : Finset Site) : Measurable (kernel k w S) :=
  ENNReal.measurable_ofReal.comp (measurable_unitGasTerm Prod.fst _ w measurable_fst measurable_const S)

 theorem kernel_update (k : ℕ) (w : Site → ℝ) (S : Finset Site) (q : Fin k → Site)
    (i : Fin k) (s : Site) :
    unitGasTerm Prod.fst (fun _=>1) w S (Function.update q i s)=
      (∏ a∈S,w a)*interaction (fun (_:Unit) (_:Fin k⊕S)=>(1:ℝ))
        (fun _=>Function.update (Prod.fst ∘ Sum.elim q Subtype.val) (Sum.inl i) s.1) := by
  have he : Prod.fst ∘ Sum.elim (Function.update q i s) (Subtype.val : S → Site) =
      Function.update (Prod.fst ∘ Sum.elim q Subtype.val) (Sum.inl i) s.1 := by
    funext j
    rcases j with j|a
    · by_cases hj : j=i
      · subst j
        simp only [Function.comp_apply,Sum.elim_inl,Function.update_self]
      · simp only [Function.comp_apply,Sum.elim_inl,Function.update_of_ne hj,
          Function.update_of_ne (show Sum.inl j≠(Sum.inl i : Fin k⊕S) from fun h=>hj (Sum.inl_injective h))]
    · simp only [Function.comp_apply,Sum.elim_inr,
        Function.update_of_ne (show Sum.inr a≠(Sum.inl i : Fin k⊕S) from fun h=>by cases h)]
  simp only [unitGasTerm,Finset.prod_const_one,mul_one]
  rw [he]
  congr 2
 theorem kernel_atom_replacement (D : ClassDRationalDesign) (pt : ℕ → ℝ) (Γ : Contour)
    (hΓ : AllowedContour D pt Γ) (ρ : ℝ) (K : ℕ) {R : ℝ} (hR : 0≤R)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (μ : Measure Site),
      Γ.measure.withDensity (fun s=>ENNReal.ofReal (Real.exp (-(n:ℝ)*(ep D).gasV pt 0 s))) ≤ μ →
      ∀ k (S : Finset Site) (w : Site → ℝ), (∀ x,0≤w x) → k+S.card≤K*n →
      ∀ q i a, ‖a.1‖≤R → a.1.im=0 → a.2.1<(helperCosets D++probeCosets D).length →
      ENNReal.ofReal (Pointwise.atomWeight D ρ n 0 a)*kernel k w S (Function.update q i a) ≤
        ENNReal.ofReal (Real.exp (ε*(n:ℝ)^2))*∫⁻ x,kernel k w S (Function.update q i x) ∂μ := by
  filter_upwards [atom_interaction_contour D pt Γ hΓ ρ K hR hε] with n hn
  intro μ hμ k S w hw hk q i a ha him hv
  let W : ℝ := ∏ b∈S,w b
  have hW : 0≤W := Finset.prod_nonneg (fun b _=>hw b)
  let H (s : Site) : ℝ := interaction (fun (_:Unit) (_:Fin k⊕S)=>(1:ℝ))
    (fun _=>Function.update (Prod.fst ∘ Sum.elim q Subtype.val) (Sum.inl i) s.1)
  have hH (s : Site) : 0≤H s := interaction_nonneg _ _
  let g (s : Site) := ENNReal.ofReal (Real.exp (-(n:ℝ)*(ep D).gasV pt 0 s))
  have hg : Measurable g := by
    dsimp [g]
    simp only [gasV_eq]
    change Measurable (fun s : Site=>ENNReal.ofReal (Real.exp (-(n:ℝ)*continuumField D pt s.1)))
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul ((continuumField_continuous D pt).comp continuous_fst))).measurable
  have hG : Measurable (fun s=>kernel k w S (Function.update q i s)) :=
    (measurable_kernel k w S).comp (measurable_update q)
  have he (s : Site) : kernel k w S (Function.update q i s)=ENNReal.ofReal W*ENNReal.ofReal (H s) := by
    rw [kernel,kernel_update,ENNReal.ofReal_mul hW]
  have hInt : (∫⁻ s,kernel k w S (Function.update q i s) ∂Γ.measure.withDensity g)=
      ENNReal.ofReal W*∫⁻ s,ENNReal.ofReal (H s*Real.exp (-(n:ℝ)*(ep D).gasV pt 0 s)) ∂Γ.measure := by
    rw [lintegral_withDensity_eq_lintegral_mul Γ.measure hg hG]
    calc
      _ = ∫⁻ s,ENNReal.ofReal W*ENNReal.ofReal (H s*Real.exp (-(n:ℝ)*(ep D).gasV pt 0 s)) ∂Γ.measure := by
        apply lintegral_congr
        intro s
        dsimp only [Pi.mul_apply]
        rw [he,ENNReal.ofReal_mul (hH s)]
        dsimp only [g,Pi.mul_apply]
        ring
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hc : Fintype.card (Fin k⊕S)≤K*n := by simpa using hk
  have hh := hn (Fin k⊕S) hc (Prod.fst ∘ Sum.elim q Subtype.val) (Sum.inl i) a ha him hv
  change ENNReal.ofReal (Pointwise.atomWeight D ρ n 0 a*H a)≤
    ENNReal.ofReal (Real.exp (ε*(n:ℝ)^2))*∫⁻ s,ENNReal.ofReal (H s*Real.exp (-(n:ℝ)*(ep D).gasV pt 0 s)) ∂Γ.measure at hh
  calc
    _ = ENNReal.ofReal W*ENNReal.ofReal (Pointwise.atomWeight D ρ n 0 a*H a) := by
      rw [he,ENNReal.ofReal_mul (by unfold Pointwise.atomWeight; apply mul_nonneg _ (Real.exp_pos _).le; unfold EP.fugMod; split <;> positivity)]
      ring
    _ ≤ ENNReal.ofReal W*(ENNReal.ofReal (Real.exp (ε*(n:ℝ)^2))*∫⁻ s,ENNReal.ofReal (H s*Real.exp (-(n:ℝ)*(ep D).gasV pt 0 s)) ∂Γ.measure) :=
      mul_le_mul le_rfl hh bot_le bot_le
    _ = ENNReal.ofReal (Real.exp (ε*(n:ℝ)^2))*(∫⁻ s,kernel k w S (Function.update q i s) ∂Γ.measure.withDensity g) := by rw [hInt];ring
    _ ≤ _ := mul_le_mul le_rfl (lintegral_mono' hμ le_rfl) bot_le bot_le

#print axioms kernel_atom_replacement
end CatalanCore.Uniform.Decay.Machine.Lowner.EndpointMixture



