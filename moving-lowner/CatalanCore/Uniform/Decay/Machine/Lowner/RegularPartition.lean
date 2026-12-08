module
public import CatalanCore.Uniform.Decay.Machine.Lowner.RegularIntegral
public import CatalanCore.Uniform.Decay.Machine.Lowner.WeightedMixedPartition
public import CatalanCore.Uniform.Decay.Machine.Lowner.EPBound
public import CatalanCore.Uniform.Decay.Machine.Lowner.AssemblyBounds
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Filter CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open scoped ENNReal BigOperators

theorem atomDensity_on_sites (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ) (n : ℕ)
    (s : Site) (hs : s∈(ep D).sites pt n 0) : atomDensity D pt ρ n s=atomWeight D ρ n 0 s := by
  classical
  obtain ⟨c,hc,hs⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hs
  apply atomDensity_eq
  · simp
  · simpa only [ep] using c.isLt

theorem regular_gas_le_Z_eventually (D : ClassDRationalDesign) (x : ℝ) (γ : ℝ → ℂ)
    (hΓ : AllowedContour D (resolve D x) (reflectedContour γ)) (ρ : ℝ) (K p : ℕ)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ i : D.familyOf.ι,D.familyOf.Adm i →
      ∀ hs : D.toClassDDesign.nativeScale i=n,∀ T : Finset i.2,
      T.card+(D.geometry i.1).k+(memberProbeSites D i T n hs).card≤K*n →
      ENNReal.ofReal (Real.exp (-(n : ℝ)^2*(frozen D).energy (resolve D x)))*
        (∫⁻ u : Fin (T.card+(D.geometry i.1).k) → Site,
          barePolynomialGasTerm D (resolve D x) ρ n p (memberProbeSites D i T n hs) u
            ∂Measure.pi (fun _ => regularGasMeasure D (resolve D x) γ ρ n i.1 x)) ≤
      ENNReal.ofReal (Real.exp (ε*(n : ℝ)^2))*
        (((interiorHelperSites D i.1 x n).card+1 : ℕ) : ℝ≥0∞)^(T.card+(D.geometry i.1).k)*
        ENNReal.ofReal ((ep D).Z (resolve D x) (fun _ => reflectedContour γ) (N D (mode D i)) 1 n ρ) := by
  classical
  have hx : x<0 := by simpa only [resolve_crossing] using hΓ.1
  obtain ⟨R,hR,hbound⟩ := allHelperSites_bounded D x hx
  filter_upwards [weighted_mixed_partition_eventually D (resolve D x) (reflectedContour γ)
    hΓ K p hR hε,minor_particle_count D] with n hn hcount i hi hs T hk
  let A := interiorHelperSites D i.1 x n
  let S := memberProbeSites D i T n hs
  let k := T.card+(D.geometry i.1).k
  have hA : A⊆(ep D).sites (resolve D x) n 0 := interiorHelperSites_subset D i.1 hx hn.1 hs
  have hS : S⊆(ep D).sites (resolve D x) n 0 := memberProbeSites_subset D _ i T hn.1 hs 0
  have hnorm : ∀ a∈A,‖a.1‖≤R := by
    intro a ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ha
    exact (hbound n i.1 hn.1 hs _
      (Finset.mem_image.mpr ⟨q,(Finset.mem_filter.mp hq).1,rfl⟩)).2.1
  have hb := hn.2 k (atomWeight D ρ n 0) (atomWeight_nonneg D ρ n)
    ((ep D).sites (resolve D x) n 0) A S hA hS
    (interiorHelperSites_weight D (resolve D x) ρ x hn.1 i.1) hnorm hk
  have hc : k+S.card=count D (mode D i) n := by
    dsimp [k,S]
    rw [memberProbeSites_card D i T hn.1 hs]
    exact hcount i hi hs T
  rw [hc] at hb
  rw [regular_bare_integral D (resolve D x) γ hΓ ρ x hn.1 i.1 p k S]
  simp_rw [unitGasTerm_atom_congr (continuumDensity D (resolve D x) n)
    (atomDensity D (resolve D x) ρ n) (atomWeight D ρ n 0) S
    (fun s hs => atomDensity_on_sites D (resolve D x) ρ n s (hS hs))]
  have he := ordinary_partition_le_EP D (resolve D x) (reflectedContour γ) hΓ ρ (mode D i) n
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ)^2*(frozen D).energy (resolve D x)))*
        (ENNReal.ofReal (Real.exp (ε*(n : ℝ)^2))*((A.card+1 : ℕ) : ℝ≥0∞)^k*_ ) :=
      mul_le_mul_of_nonneg_left hb bot_le
    _ = (ENNReal.ofReal (Real.exp (ε*(n : ℝ)^2))*((A.card+1 : ℕ) : ℝ≥0∞)^k)*_ := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left he bot_le

#print axioms regular_gas_le_Z_eventually
end CatalanCore.Uniform.Decay.Machine.Lowner
