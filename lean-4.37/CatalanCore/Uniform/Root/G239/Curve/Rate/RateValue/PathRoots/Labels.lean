module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PathRoots.Limits
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.HalfIdentification
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.PathRootProof
open Continuation NodePairing Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

def halfRateIndex (j : Fin 3) : Fin 9 := ⟨j.val+2,by omega⟩
@[simp] theorem halfRateSheet (j : Fin 3) : ratePathSheet (halfRateIndex j)=j.castSucc := by fin_cases j <;> rfl
@[simp] theorem halfRateAnchor (j : Fin 3) : ratePathAnchor (halfRateIndex j)=1/2 := by fin_cases j <;> rfl
@[simp] theorem halfRatePower (j : Fin 3) : ratePathPower (halfRateIndex j)=1 := by fin_cases j <;> rfl

theorem half_primary_physical (u : Fin 3 → ℝ → ℂ) (j : Fin 3) (s : ℝ) :
    halfPhysical u j.castSucc s=chartPhysical j.castSucc (1/2) (5/4) 1 (u j) s := by
  have hi : j.castSucc.val<3 := j.isLt
  simp only [halfPhysical,dif_pos hi]
  have he : (⟨j.castSucc.val,hi⟩ : Fin 3)=j := by ext; rfl
  rw [he]
  unfold chartPhysical
  congr 1
  fin_cases j <;> norm_num [halfReference,Source.physicalReference]

theorem rate_half_label (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : MarkedEnumeration (familyData t) r) (H : HalfChartRoots t) (j : Fin 3) :
    ∀ s∈Ioo (0:ℝ) 1,
      r j.castSucc (infinityPath (1/2) (5/4) 1 s)=
      chartPhysical j.castSucc (1/2) (5/4) 1 (rateModel t (halfRateIndex j)).value s := by
  intro s hs
  let M := rateModel t (halfRateIndex j)
  have hclose : ‖H.u j s-inputFunction (rateUnitInput (halfRateIndex j)) s‖≤1/1000 := by
    have hh := (H.close j s ⟨hs.1.le,hs.2.le⟩).trans (by norm_num : (1:ℝ)/1000000≤1/1000)
    fin_cases j <;> simpa [halfApprox,seedFunction,inputFunction,rateUnitInput,halfRateIndex] using hh
  have hroot := H.quartic j.castSucc s hs
  rw [half_primary_physical] at hroot
  have hchart : chartEquation (familyData t) (ratePathSheet (halfRateIndex j))
      (ratePathAnchor (halfRateIndex j)) (5/4) (ratePathPower (halfRateIndex j)) s (H.u j s)=0 := by
    simpa only [halfRateSheet,halfRateAnchor,halfRatePower] using
      (chartEquation_physical_iff t j.castSucc (1/2) (5/4) (by norm_num) 1 (by decide) s hs (H.u j s)).mpr hroot
  have he := M.unique s ⟨hs.1.le,hs.2.le⟩ (H.u j s) hclose hchart
  have hm := half_model_eq_marked t r hr H j.castSucc s hs
  rw [half_primary_physical] at hm
  simpa only [chartPhysical,he] using hm

theorem rate_simple_label (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : MarkedEnumeration (familyData t) r) (i : Fin 9)
    (hi : ratePathSheet i=0 ∨ ratePathSheet i=2) :
    ∀ s∈Ioo (0:ℝ) 1,
      r (ratePathSheet i) (infinityPath (ratePathAnchor i) (5/4) (ratePathPower i) s)=
      chartPhysical (ratePathSheet i) (ratePathAnchor i) (5/4) (ratePathPower i) (rateModel t i).value s := by
  let M := rateModel t i
  have hv := chartPhysical_continuousOn (ratePathSheet i) (ratePathAnchor i) (5/4) (by norm_num)
    (ratePathPower i) M.value M.continuous
  have hq := M.physical
  have hn := rate_path_ne_node t i
  have ht := chartPhysical_infinity (ratePathSheet i) (ratePathAnchor i) (5/4) (by norm_num)
    (ratePathPower i) (ratePathPower_pos i) M.value M.continuous
  rcases hi with hi | hi
  · rw [hi] at hv hq ht ⊢
    exact rate_infinity_path_match t r hr 0 (ratePathAnchor i) (ratePathPower i) (ratePathPower_pos i)
      _ hv hq (fun s _ => hn s) (by simpa [infinityMark] using ht)
  · rw [hi] at hv hq ht ⊢
    exact rate_infinity_path_match t r hr 1 (ratePathAnchor i) (ratePathPower i) (ratePathPower_pos i)
      _ hv hq (fun s _ => hn s) (by simpa [infinityMark] using ht)

theorem simple_negative_finite_mark (d : AlgebraicData CatalanCore.GNV.g239) (b : Bool) :
    let c : ℂ := -(if b then (AlgebraicData.b2 CatalanCore.GNV.g239:ℂ)
      else (AlgebraicData.b1 CatalanCore.GNV.g239:ℂ))
    let A := rateFiniteCoefficients d b (Fields.Sheets.Marked.finitePole b)
    A 1+2*A 2*c+3*A 3*c^2+4*A 4*c^3≠0 := by
  cases b <;>
    norm_num [rateFiniteCoefficients,Fields.Sheets.Marked.finitePolePolynomial,
      Fields.Sheets.Marked.finitePole,AlgebraicData.zeroPolynomial,AlgebraicData.onePolynomial,
      AlgebraicData.N2,AlgebraicData.N3,AlgebraicData.N4,AlgebraicData.A0,AlgebraicData.B0,
      AlgebraicData.A1,AlgebraicData.B1,AlgebraicData.A3,AlgebraicData.B4,AlgebraicData.beta,add_mul,sub_mul,neg_mul,
      AlgebraicData.a1,AlgebraicData.a2,AlgebraicData.a3,AlgebraicData.b1,AlgebraicData.b2,CatalanCore.GNV.g239] <;>
    intro he
  all_goals
    have hr := congrArg Complex.re he
    norm_num [sub_mul,neg_mul,Complex.div_re,Complex.normSq_apply] at hr
    linarith

theorem rate_zero_three_label (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : MarkedEnumeration (familyData t) r) :
    ∀ s∈Ioo (0:ℝ) 1, r 3 (infinityPath 0 (5/4) 2 s)=
      chartPhysical 3 0 (5/4) 2 (rateModel t 6).value s := by
  let M := rateModel t 6
  have hv := chartPhysical_continuousOn 3 0 (5/4) (by norm_num) 2 M.value M.continuous
  have hq : ∀ s∈Ioo (0:ℝ) 1, (familyData t).G (chartPhysical 3 0 (5/4) 2 M.value s)
      (infinityPath 0 (5/4) 2 s)=0 := by simpa [ratePathSheet,ratePathAnchor,ratePathPower] using M.physical
  have ht := chartPhysical_zero_limit (5/4) (by norm_num) 2 (by decide) M.value M.continuous
  simpa [Fields.Sheets.Marked.finitePole] using rate_finite_path_match t r hr false 1 2 (by decide)
    _ hv hq (by simpa [Fields.Sheets.Marked.finitePole] using ht)
    (by simpa using simple_negative_finite_mark (familyData t) false)

theorem rate_one_three_label (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : MarkedEnumeration (familyData t) r) :
    ∀ s∈Ioo (0:ℝ) 1, r 3 (infinityPath 1 (5/4) 4 s)=
      chartPhysical 3 1 (5/4) 4 (rateModel t 8).value s := by
  let M := rateModel t 8
  have hv := chartPhysical_continuousOn 3 1 (5/4) (by norm_num) 4 M.value M.continuous
  have hq : ∀ s∈Ioo (0:ℝ) 1, (familyData t).G (chartPhysical 3 1 (5/4) 4 M.value s)
      (infinityPath 1 (5/4) 4 s)=0 := by simpa [ratePathSheet,ratePathAnchor,ratePathPower] using M.physical
  have ht := chartPhysical_one_limit (5/4) (by norm_num) 4 (by decide) M.value M.continuous
  simpa [Fields.Sheets.Marked.finitePole] using rate_finite_path_match t r hr true 1 4 (by decide)
    _ hv hq (by simpa [Fields.Sheets.Marked.finitePole] using ht)
    (by simpa using simple_negative_finite_mark (familyData t) true)

theorem rate_all_labels (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : MarkedEnumeration (familyData t) r) :
    ∀ i s, s∈Ioo (0:ℝ) 1 →
      r (ratePathSheet i) (infinityPath (ratePathAnchor i) (5/4) (ratePathPower i) s)=
      chartPhysical (ratePathSheet i) (ratePathAnchor i) (5/4) (ratePathPower i) (rateModel t i).value s := by
  obtain ⟨H⟩ := family_half_chart_roots t
  intro i
  fin_cases i
  · exact rate_simple_label t r hr 0 (by left; rfl)
  · exact rate_simple_label t r hr 1 (by right; rfl)
  · simpa [halfRateIndex,ratePathSheet,ratePathAnchor,ratePathPower] using rate_half_label t r hr H 0
  · simpa [halfRateIndex,ratePathSheet,ratePathAnchor,ratePathPower] using rate_half_label t r hr H 1
  · simpa [halfRateIndex,ratePathSheet,ratePathAnchor,ratePathPower] using rate_half_label t r hr H 2
  · exact rate_simple_label t r hr 5 (by right; rfl)
  · exact rate_zero_three_label t r hr
  · exact rate_simple_label t r hr 7 (by right; rfl)
  · exact rate_one_three_label t r hr
#print axioms rate_all_labels
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.PathRootProof
