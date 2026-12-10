module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.MixedField
public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.Sources

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open CatalanCore.Uniform.Decay.Class

noncomputable def configSite (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ)
    (n : ℕ) (q : ArcLabel D) : Site :=
  (scaledConfig D γ x n q,Sum.elim (fun _ => 0)
    (fun q => (Fintype.equivFin (Helper D) (groupedResidueHelper D q)).val) q,0)

noncomputable def configGasWeight (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (γ : ℝ → ℂ) (ρ : ℝ) (n : ℕ) (q : ArcLabel D) : ℝ :=
  match q with
  | Sum.inl _ => Real.exp (-(n:ℝ)*(ep D).gasV pt 0 (configSite D γ (pt 0) n q))
  | Sum.inr _ => atomWeight D ρ n 0 (configSite D γ (pt 0) n q)

noncomputable def arcDensity (D : ClassDRationalDesign) (γ : ℝ → ℂ) (n : ℕ) : ArcLabel D → ℝ :=
  Sum.elim (Sum.elim
    (fun t => ‖deriv (fun s => (n:ℂ)*γ s) t‖/(n:ℝ))
    (fun t => ‖deriv (fun s => (n:ℂ)*star (γ s)) t‖/(n:ℝ))) (fun _ => 1)

theorem helper_site_valid (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ) (n : ℕ)
    (q : (GroupedResidueLabel D)) :
    (configSite D γ x n (Sum.inr q)).2.1<(helperCosets D++probeCosets D).length := by
  have h := (Fintype.equivFin (Helper D) (groupedResidueHelper D q)).isLt
  simpa only [configSite,Sum.elim_inr,List.length_append,helperCosets,List.length_ofFn] using
    lt_of_lt_of_le h (Nat.le_add_right _ _)

theorem helper_site_real (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ) (n : ℕ)
    (q : (GroupedResidueLabel D)) : (configSite D γ x n (Sum.inr q)).1.im=0 := by
  simp [configSite,scaledConfig,configHelper,helperPoint,← Complex.ofReal_natCast,Complex.div_ofReal_im]

theorem probeInd_range (D : ClassDRationalDesign) (k : Fin (ep D).nSp) (s : Site) :
    0≤(ep D).probeInd k s ∧ (ep D).probeInd k s≤1 := by
  simp only [EP.probeInd,ep]
  split_ifs <;> norm_num

theorem probeInd_zero_of_neg (D : ClassDRationalDesign) (k : Fin (ep D).nSp) (s : Site)
    (hs : s.1.re<0) : (ep D).probeInd k s=0 := by
  change (if s.1.im=0 ∧ ∃ iv ∈ List.ofFn (fun j : Fin D.blocks.common.n =>
    ((D.blocks.common.block j).u,(D.blocks.common.block j).v)),
      (iv.1:ℝ) ≤ s.1.re ∧ s.1.re ≤ (iv.2:ℝ) then (1:ℝ) else 0)=0
  rw [if_neg]
  rintro ⟨him,iv,hiv,hlo,hhi⟩
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hiv
  have hu : (0:ℝ)≤(D.blocks.common.block j).u := by exact_mod_cast (D.blocks.common.block j).hu
  linarith

theorem helper_probe_zero (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ) (n : ℕ)
    (hn : 0<n) (q : (GroupedResidueLabel D)) (hq : ¬NearLabel D x n (Sum.inr q)) :
    (ep D).probeInd 0 (configSite D γ x n (Sum.inr q))=0 := by
  apply probeInd_zero_of_neg
  have hq' : (helperPoint D ((n:ℝ)*x) q).re≤-1 := le_of_not_gt hq
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  change (helperPoint D ((n:ℝ)*x) q/(n:ℂ)).re<0
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_re]
  exact div_neg_of_neg_of_pos (by linarith) hnR

theorem configGasWeight_nonneg (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (γ : ℝ → ℂ) (ρ : ℝ) (n : ℕ) (q : ArcLabel D) : 0≤configGasWeight D pt γ ρ n q := by
  rcases q with t|q
  · exact (Real.exp_pos _).le
  · rw [configGasWeight,atomWeight,fugMod_eq_one D 0 _ (helper_site_valid D γ (pt 0) n q),one_mul]
    exact (Real.exp_pos _).le

#print axioms helper_site_valid
#print axioms helper_probe_zero
end CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise

