module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.JoinFacts
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.ZeroLabel
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.HalfSimpleLabels
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Complex Set RateIntegrals PeriodSigns
open PeriodSigns.Arithmetic.Unit Arithmetic

theorem half_model_eq_marked_three_of_join (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : MarkedEnumeration (familyData t) r) (H : HalfChartRoots t) (Z : ZeroChartRoot t)
    (hL : ‖seedTime unitScale joinApproximation 0-zeroMiddleCentre‖≤1/1000000)
    (hR : ‖seedTime unitScale joinApproximation 1-halfMiddleCentre 3‖≤1/1000000) :
    ∀ s∈Ioo (0:ℝ) 1, r 3 (infinityPath (1/2) (5/4) 1 s)=halfPhysical H.u 3 s := by
  obtain ⟨f,hf,hq,hclose,hu⟩ := exists_join_root t
  have hb0 : ‖zeroPhysical Z.u (1/2)-seedTime unitScale joinApproximation 0‖≤1/10000 := by
    calc
      _≤‖zeroPhysical Z.u (1/2)-zeroMiddleCentre‖+
        ‖zeroMiddleCentre-seedTime unitScale joinApproximation 0‖ := by simpa only [dist_eq_norm] using dist_triangle (zeroPhysical Z.u (1/2)) zeroMiddleCentre (seedTime unitScale joinApproximation 0)
      _≤1/1000000+1/1000000 := add_le_add Z.middle_disc (by simpa only [norm_sub_rev] using hL)
      _≤_ := by norm_num
  have hb1 : ‖halfPhysical H.u 3 (1/2)-seedTime unitScale joinApproximation 1‖≤1/10000 := by
    calc
      _≤‖halfPhysical H.u 3 (1/2)-halfMiddleCentre 3‖+
        ‖halfMiddleCentre 3-seedTime unitScale joinApproximation 1‖ := by simpa only [dist_eq_norm] using dist_triangle (halfPhysical H.u 3 (1/2)) (halfMiddleCentre 3) (seedTime unitScale joinApproximation 1)
      _≤1/1000000+1/1000000 := add_le_add (H.middle_disc 3) (by simpa only [norm_sub_rev] using hR)
      _≤_ := by norm_num
  have hzeroPath : infinityPath 0 (5/4) 2 (1/2)=(5/4:ℂ)*I := by norm_num [infinityPath]; ring
  have hhalfPath : infinityPath (1/2) (5/4) 1 (1/2)=(1/2:ℂ)+(5/4)*I := by norm_num [infinityPath]; ring
  have h0 : zeroPhysical Z.u (1/2)=f 0 := hu 0 _
    (by simpa only [Set.Icc.coe_zero,joinPath_zero,hzeroPath] using Z.quartic (1/2) (by norm_num)) hb0
  have h1 : halfPhysical H.u 3 (1/2)=f 1 := hu 1 _
    (by simpa only [Set.Icc.coe_one,joinPath_one,hhalfPath] using H.quartic 3 (1/2) (by norm_num)) hb1
  have hmark0 : f 0=r 3 (joinPath 0) := by
    rw [← h0,joinPath_zero,← hzeroPath]
    exact (zero_model_eq_marked_three t r hr Z (1/2) (by norm_num)).symm
  letI : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  have hall := marked_path_identification (familyData t) r hr.analytic hr.quartic hr.injective
    (fun s : unitInterval => joinPath s) (joinPath_continuous.comp continuous_subtype_val)
    (fun s => joinPath_upper s.property) (fun s => joinPath_ne_node t s.property)
    f hf hq 3 0 hmark0
  have hm : r 3 (infinityPath (1/2) (5/4) 1 (1/2))=halfPhysical H.u 3 (1/2) := by
    have hh : f 1=r 3 (joinPath 1) := by simpa only [Set.Icc.coe_one] using hall 1
    rw [hhalfPath,← joinPath_one,← hh,← h1]
  let T := Ioo (0:ℝ) 1
  letI : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Ioo
  let γ := infinityPath (1/2) (5/4) 1
  have hγ : Continuous (fun s : T => γ s) :=
    continuousOn_iff_continuous_domRestrict.mp (infinityPath_continuousOn (1/2) (5/4) 1)
  have hup (s : T) : 0<(γ s).im := infinityPath_upper (1/2) (by norm_num) 1 s.property
  have hmodel (k : Fin 4) : Continuous (fun s : T => halfPhysical H.u k s) :=
    continuousOn_iff_continuous_domRestrict.mp (H.physical_continuous k)
  have hmarked : Continuous (fun s : T => r 3 (γ s)) :=
    continuous_iff_continuousAt.mpr (fun s => (hr.analytic 3 (γ s) (hup s)).continuousAt.comp
      (f := fun s : T => γ s) hγ.continuousAt)
  have he := enumeration_eq_of_one_point (fun k (s : T) => halfPhysical H.u k s)
    (fun s : T => r 3 (γ s)) hmodel hmarked (fun s => H.injective s s.property)
    (fun s => upper_roots_cover (familyData t) _ (H.injective s s.property) (hup s)
      (fun i => H.quartic i s s.property) (hr.quartic 3 (γ s) (hup s))) 3 ⟨1/2,by norm_num [T]⟩ hm
  intro s hs
  exact he ⟨s,hs⟩

theorem half_model_eq_marked_of_join (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : MarkedEnumeration (familyData t) r) (H : HalfChartRoots t) (Z : ZeroChartRoot t)
    (hL : ‖seedTime unitScale joinApproximation 0-zeroMiddleCentre‖≤1/1000000)
    (hR : ‖seedTime unitScale joinApproximation 1-halfMiddleCentre 3‖≤1/1000000) :
    ∀ k s, s∈Ioo (0:ℝ) 1 → r k (infinityPath (1/2) (5/4) 1 s)=halfPhysical H.u k s := by
  have h0 := half_model_eq_marked_zero t r hr H
  have h2 := half_model_eq_marked_two t r hr H
  have h3 := half_model_eq_marked_three_of_join t r hr H Z hL hR
  intro k s hs
  fin_cases k
  · exact h0 s hs
  · let z := infinityPath (1/2) (5/4) 1 s
    have hup : 0<z.im := infinityPath_upper (1/2) (by norm_num) 1 hs
    have hinj := hr.injective z hup (infinityPath_ne_node t (1/2) (5/4) (by norm_num) 1 s)
    obtain ⟨j,hj⟩ := upper_roots_cover (familyData t) _ (H.injective s hs) hup
      (fun j => H.quartic j s hs) (hr.quartic 1 z hup)
    fin_cases j
    · have hh := hinj (hj.trans (h0 s hs).symm)
      norm_num at hh
    · exact hj
    · have hh := hinj (hj.trans (h2 s hs).symm)
      norm_num at hh
    · have hh := hinj (hj.trans (h3 s hs).symm)
      norm_num at hh
  · exact h2 s hs
  · exact h3 s hs
#print axioms half_model_eq_marked_of_join
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
