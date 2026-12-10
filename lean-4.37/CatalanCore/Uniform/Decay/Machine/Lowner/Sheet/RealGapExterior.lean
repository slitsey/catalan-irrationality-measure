module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealGapNumbers
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealIntervalGeometryNumbers
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealHolomorphic
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.DensityTails
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Infinity
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex Filter Topology
open CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
 theorem numbersCollection_exterior {D : ClassDRationalDesign} (n : Numbers D) {K : Set ℂ}
    (hcuts : ∀ q∈Band.densityCuts n.data n.J,(q:ℂ)∈K)
    (hivs : ∀ iv∈numbersIntervalSet n,Complex.ofReal '' Icc iv.1 iv.2⊆K)
    {x : ℝ} (hx : (x:ℂ)∉K) : x∉Icc (Band.densityCutMin n.data n.J) (Band.densityCutMax n.data n.J) := by
  classical
  have hn : x∉Band.densityCuts n.data n.J := fun hh => hx (hcuts x hh)
  intro hxi
  have hl : Band.densityCutMin n.data n.J∈Band.densityCuts n.data n.J := Finset.min'_mem _ _
  have hr : Band.densityCutMax n.data n.J∈Band.densityCuts n.data n.J := Finset.max'_mem _ _
  have hxl : Band.densityCutMin n.data n.J<x := lt_of_le_of_ne hxi.1 (by intro hh; exact hn (hh ▸ hl))
  have hxr : x<Band.densityCutMax n.data n.J := lt_of_le_of_ne hxi.2 (by intro hh; exact hn (hh.symm ▸ hr))
  have hout : ∀ iv∈n.intervals,x∉Ioo iv.1 iv.2 := by
    intro iv hi hh
    exact hx (hivs iv ((numbersInterval_mem n).mpr (Or.inr hi)) ⟨x,Ioo_subset_Icc_self hh,rfl⟩)
  obtain ⟨iv,hi,hiv⟩ := n.exists_gap_hit hl hr hxl hxr hn hout
  exact hx (hivs iv ((numbersInterval_mem n).mpr (Or.inl hi)) ⟨x,Ioo_subset_Icc_self hiv,rfl⟩)
 theorem numbers_density_zero_exterior {D : ClassDRationalDesign} (n : Numbers D) :
    ∀ x : ℝ,x∉Icc (Band.densityCutMin n.data n.J) (Band.densityCutMax n.data n.J) →
      Band.prospectiveDensity n.data n.toNumbersAlgebra.phase n.J x=0 := by
  obtain ⟨f,B,hf,hf0,hfd,hB,hB0,hfe,hBe⟩ := Band.infinity_closed_germs n.data n.admissible
    n.N_degree n.discriminant_degree n.even_roots n.toNumbersAlgebra.phase_spec.1
    n.toNumbersAlgebra.phase_spec.2.2.1 n.toNumbersAlgebra.phase_spec.2.1
    n.toNumbersAlgebra.potential_differentiable (n.data.potential_I n.toNumbersAlgebra.phase)
    n.toNumbersAlgebra.potential_derivative n.phase_infinity_mark
  obtain ⟨hl,hr⟩ := Band.rawPhase_limits_of_closed_germ n.data n.admissible
    n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.2.1
    n.toNumbersAlgebra.phase_spec.2.1 hf hf0 hfe
  exact Band.prospectiveDensity_zero_outside_cuts n.data n.toNumbersAlgebra.certificate n.admissible
    n.toNumbersAlgebra.phase_spec.1.continuousOn n.toNumbersAlgebra.phase_spec.2.1 n.J hl hr
 theorem cover_physical_im_density (L : AnalyticLeg) (d : Data) (hd : d.Admissible) {J x : ℝ}
    (ha : L.γ 0=(d.ξ:ℂ)+(d.η:ℂ)*I) (hJ : L.γ 1=(J:ℂ))
    (hup : ∀ t∈Ico (0:ℝ) 1,0<(L.γ (t:ℂ)).im) (hxJ : x≠J)
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀ w∈upper,Complex.exp (Θ w)=d.phaseExp w) (hx : x∈Band.baseUncharged d) :
    (physicalTheta L d.ξ d.η J (Band.continuedPotential Θ) (x:ℂ)).im=
      Real.pi*(1+Band.nodeDensity d.e x-Band.prospectiveDensity d Θ J x) := by
  rw [cover_physical_real_value L d hd ha hJ hup hxJ hΘ hΘ0 hexp hx.1 hx.2.1 hx.2.2,
    Band.prospectiveDensity_eq d Θ J hx]
  change (if x<J then -Band.rawPhase d Θ x else Band.rawPhase d Θ x).im=
    Real.pi*(1+Band.nodeDensity d.e x-(1+Band.nodeDensity d.e x+Band.sideFactor J x*(Band.rawPhase d Θ x).im))
  by_cases hh : x<J <;> simp only [Band.sideFactor,hh,ite_true,ite_false,Complex.neg_im] <;> field_simp <;> ring
 theorem numbers_exterior_regular {D : ClassDRationalDesign} (n : Numbers D) {x : ℝ}
    (hx : x∉Icc (Band.densityCutMin n.data n.J) (Band.densityCutMax n.data n.J)) :
    x≠n.J ∧ x∈Band.baseUncharged n.data ∧ (∀ r∈n.data.roots,x≠r) ∧ Band.nodeDensity n.data.e x=0 := by
  have hn : x∉Band.densityCuts n.data n.J := by
    intro hh
    exact hx ⟨Band.densityCut_min_le _ _ hh,Band.densityCut_le_max _ _ hh⟩
  refine ⟨(by intro hh; exact hn (by simp [Band.densityCuts,hh])),
    Band.baseUncharged_of_not_mem_densityCuts n.data n.admissible n.J x hn,
    (by intro r hr hh; exact hn (by simp [Band.densityCuts,hh,hr])),?_⟩
  have hout : x<Band.densityCutMin n.data n.J ∨ Band.densityCutMax n.data n.J<x := by
    rcases not_and_or.mp hx with hh|hh
    · exact Or.inl (lt_of_not_ge hh)
    · exact Or.inr (lt_of_not_ge hh)
  rcases hout with hh|hh
  · have h0 : x<0 := hh.trans_le (Band.densityCut_min_le _ _ (by simp [Band.densityCuts]))
    have h1 : x<1 := by linarith
    simp [Band.nodeDensity,not_lt.mpr h0.le,not_lt.mpr h1.le]
  · have h1 : 1<x := (Band.densityCut_le_max _ _ (by simp [Band.densityCuts])).trans_lt hh
    have he : n.data.e<x := (Band.densityCut_le_max _ _ (by simp [Band.densityCuts])).trans_lt hh
    simp [Band.nodeDensity,not_lt.mpr h1.le,not_lt.mpr he.le]
 theorem numbers_exterior_axis_interval {D : ClassDRationalDesign} (n : Numbers D) (L : AnalyticLeg)
    (ha : L.γ 0=(n.data.ξ:ℂ)+(n.data.η:ℂ)*I) (hJ : L.γ 1=(n.J:ℂ))
    (hup : ∀ t∈Ico (0:ℝ) 1,0<(L.γ (t:ℂ)).im) {a b x : ℝ} (hx : x∈Ioo a b)
    (hout : ∀ r∈Ioo a b,r∉Icc (Band.densityCutMin n.data n.J) (Band.densityCutMax n.data n.J)) :
    DifferentiableAt ℂ (reflectedField (physicalTheta L n.data.ξ n.data.η n.J
      (Band.continuedPotential n.toNumbersAlgebra.phase))) (x:ℂ) := by
  have hr := numbers_exterior_regular n (hout x hx)
  obtain ⟨E,hE,hval,hg⟩ := physicalCover_real_germ L n.data n.admissible ha hJ hup hr.1
    n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.1 hr.2.1.1 hr.2.1.2.1 hr.2.1.2.2 hr.2.2.1
  apply reflectedField_differentiableAt_real hx hE hg
  · intro r hri
    have hr := numbers_exterior_regular n (hout r hri)
    exact cover_physical_real_continuous L n.data n.admissible ha hJ hup hr.1
      n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.1 hr.2.1.1 hr.2.1.2.1 hr.2.1.2.2 hr.2.2.1
  · intro r hri
    have hr := numbers_exterior_regular n (hout r hri)
    rw [cover_physical_im_density L n.data n.admissible ha hJ hup hr.1
      n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.phase_spec.2.2.1
      n.toNumbersAlgebra.phase_spec.2.1 hr.2.1,numbers_density_zero_exterior n r (hout r hri),hr.2.2.2]
    ring
 theorem numbers_exterior_axis {D : ClassDRationalDesign} (n : Numbers D) (L : AnalyticLeg)
    (ha : L.γ 0=(n.data.ξ:ℂ)+(n.data.η:ℂ)*I) (hJ : L.γ 1=(n.J:ℂ))
    (hup : ∀ t∈Ico (0:ℝ) 1,0<(L.γ (t:ℂ)).im) {x : ℝ}
    (hx : x∉Icc (Band.densityCutMin n.data n.J) (Band.densityCutMax n.data n.J)) :
    DifferentiableAt ℂ (reflectedField (physicalTheta L n.data.ξ n.data.η n.J
      (Band.continuedPotential n.toNumbersAlgebra.phase))) (x:ℂ) := by
  rcases not_and_or.mp hx with hl|hr
  · apply numbers_exterior_axis_interval n L ha hJ hup (a:=x-1) (b:=Band.densityCutMin n.data n.J)
      (by exact ⟨by linarith,lt_of_not_ge hl⟩)
    intro r hr hh
    exact not_lt_of_ge hh.1 hr.2
  · apply numbers_exterior_axis_interval n L ha hJ hup (a:=Band.densityCutMax n.data n.J) (b:=x+1)
      (by exact ⟨lt_of_not_ge hr,by linarith⟩)
    intro r hr hh
    exact not_lt_of_ge hh.2 hr.1
 theorem numbersCollection_axis {D : ClassDRationalDesign} (n : Numbers D) (L : AnalyticLeg)
    (ha : L.γ 0=(n.data.ξ:ℂ)+(n.data.η:ℂ)*I) (hJ : L.γ 1=(n.J:ℂ))
    (hup : ∀ t∈Ico (0:ℝ) 1,0<(L.γ (t:ℂ)).im) {K : Set ℂ}
    (hcuts : ∀ q∈Band.densityCuts n.data n.J,(q:ℂ)∈K)
    (hivs : ∀ iv∈numbersIntervalSet n,Complex.ofReal '' Icc iv.1 iv.2⊆K)
    {x : ℝ} (hx : (x:ℂ)∉K) :
    DifferentiableAt ℂ (reflectedField (physicalTheta L n.data.ξ n.data.η n.J
      (Band.continuedPotential n.toNumbersAlgebra.phase))) (x:ℂ) :=
  numbers_exterior_axis n L ha hJ hup (numbersCollection_exterior n hcuts hivs hx)
#print axioms numbersCollection_axis
#print axioms numbers_density_zero_exterior
#print axioms cover_physical_im_density
end CatalanCore.Uniform.Decay.Machine.LownerSheet
