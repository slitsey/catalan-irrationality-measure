module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.ArcSource
public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.Normalized

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open Filter
open CatalanCore.Uniform.Decay.Class
open scoped BigOperators Classical

noncomputable def probeGasWeight (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ)
    (n a : ℕ) : ℝ :=
  Real.exp (-(n:ℝ)*(2*(frozen D).potential pt ((a:ℂ)/(n:ℂ))+ρ))

 theorem probeGasWeight_eq_atom (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ)
    (n a : ℕ) (s : Site) (hz : s.1=(a:ℂ)/(n:ℂ))
    (hcs : s.2.1<(helperCosets D++probeCosets D).length)
    (hp : (ep D).probeInd 0 s=1) : probeGasWeight D pt ρ n a=atomWeight D ρ n 0 s := by
  have hs : s.1.im=0 := by rw [hz];simp [← Complex.ofReal_natCast,Complex.div_ofReal_im]
  rw [probeGasWeight,atomWeight,fugMod_eq_one D 0 s hcs,one_mul,gasA_eq D ρ pt 0 s hcs hs,hp,mul_one,hz]

/-- Multiply the actual source weights and displacement factors into the exact
gas fields. The exceptional endpoint helpers have bounded cardinality. -/
theorem source_fields_configuration_bound (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (γ : ℝ → ℂ) (hΓ : AllowedContour D pt (reflectedContour γ)) (ρ H : ℝ)
    (hH : 0≤H) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ r k : ℕ,∀ S : Finset ℕ,∀ q : Fin k → ArcLabel D,
      Function.Injective (scaledConfig D γ (pt 0) n ∘ q) →
      (∀ j,arcActive D (pt 0) n r (q j)) → (k:ℝ)+S.card≤H*n →
      ∀ h : ℂ,‖h‖≤Real.exp (-ρ*(n:ℝ)) →
      ‖h‖^S.card*(∏ j,‖arcWeight D γ n r (q j)‖)*bareFields D pt γ n S q ≤
        Real.exp (ε*(n:ℝ)^2)*(∏ j,arcDensity D γ n (q j))*
        (∏ j,configGasWeight D pt γ ρ n (q j))*(∏ a ∈ S,probeGasWeight D pt ρ n a) := by
  obtain ⟨A,hA,p,hsrc⟩ := arc_source_weight D pt γ hΓ ρ
  let N : ℝ := 5*Fintype.card (Helper D)
  let B := N*|ρ|
  have hN : 0≤N := by dsimp [N];positivity
  have hB : 0≤B := by dsimp [B];positivity
  have hbudget := source_error_eventually A H B p hA hH hB hε
  filter_upwards [hsrc,hbudget,eventually_gt_atTop 0] with n hn hbn hn0 r k S q hqi hq hcount h hh
  have hL : 0≤Real.log (n+1:ℝ) := Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) n;linarith)
  have hb := hbn k (by have := Nat.cast_nonneg (α:=ℝ) S.card;linarith)
  let T := Finset.univ.filter (fun j=>NearLabel D (pt 0) n (q j))
  have hcard : (T.card:ℝ)≤N := by
    dsimp only [T,N]
    exact_mod_cast near_labels_count D γ (pt 0) n k q hqi
  have hnear : (∑ j,if NearLabel D (pt 0) n (q j) then (n:ℝ)*|ρ| else 0)=T.card*((n:ℝ)*|ρ|) := by
    rw [← Finset.sum_filter]
    simp [T]
  have hcost : T.card*((n:ℝ)*|ρ|)≤B*n*(1+Real.log (n+1:ℝ)) := by
    have hc := mul_le_mul_of_nonneg_right hcard (show (0:ℝ)≤n*|ρ| by positivity)
    have hm : 0≤B*n*Real.log (n+1:ℝ) := by positivity
    dsimp [B] at *
    nlinarith
  have hs := Finset.prod_le_prod₀ (s:=Finset.univ)
    (fun j _=>mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun j _=>hn r (q j) (hq j))
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hs
  simp only [← Real.exp_sum] at hs
  rw [hnear] at hs
  have hp : ‖h‖^S.card*(∏ a ∈ S,Real.exp (-2*(n:ℝ)*(frozen D).potential pt ((a:ℂ)/(n:ℂ))))≤
      ∏ a ∈ S,probeGasWeight D pt ρ n a := by
    have hh' (a : ℕ) : ‖h‖*Real.exp (-2*(n:ℝ)*(frozen D).potential pt ((a:ℂ)/(n:ℂ)))≤
        probeGasWeight D pt ρ n a := by
      apply (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq
      rw [probeGasWeight,← Real.exp_add]
      congr 1
      ring
    simpa only [Finset.prod_mul_distrib,Finset.prod_const] using
      Finset.prod_le_prod₀ (s:=S) (fun a _=>mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (fun a _=>hh' a)
  have hraw := mul_le_mul hs hp (by positivity) (le_trans (by positivity) hs)
  have hcoef : (A*(n:ℝ)^p)^k*Real.exp (T.card*((n:ℝ)*|ρ|))≤Real.exp (ε*(n:ℝ)^2) := by
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcost) (by positivity)).trans hb
  have hfinal := mul_le_mul_of_nonneg_right hcoef
    (show (0:ℝ)≤(∏ j,arcDensity D γ n (q j))*(∏ j,configGasWeight D pt γ ρ n (q j))*
      (∏ a ∈ S,probeGasWeight D pt ρ n a) from
      mul_nonneg (mul_nonneg (Finset.prod_nonneg (fun j _=>arcDensity_nonneg D γ n (q j)))
        (Finset.prod_nonneg (fun j _=>configGasWeight_nonneg D pt γ ρ n (q j))))
        (Finset.prod_nonneg (fun a _=>(Real.exp_pos _).le)))
  apply le_trans ?_ (by convert hfinal using 1 <;> ring)
  convert hraw using 1 <;> simp only [bareFields,Real.exp_sum,mul_pow] <;> ring

#print axioms source_fields_configuration_bound
#print axioms probeGasWeight_eq_atom
end CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise


