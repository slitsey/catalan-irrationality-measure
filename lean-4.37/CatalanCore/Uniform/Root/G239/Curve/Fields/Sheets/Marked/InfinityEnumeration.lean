module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.LeftBand
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.InfinityMatching
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem exists_infinity_upper_left_band_ordered {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) :
    ∃ r : Fin 4 → ℂ → ℂ,
      (∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im}) ∧
      (∀ i z, 0 < z.im → d.G (r i z) z=0) ∧
      (∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z)) ∧
      (∀ i, Tendsto (fun z : ℂ => z*r i z) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
        (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) i : ℂ))) ∧
      (∀ x ∈ e.interval 1, ∀ i, star (boundaryValue (r i) x)=boundaryValue (r (Equiv.swap 0 2 i)) x) ∧
      (∀ x < e.uL, (boundaryValue (r 2) x).re < (boundaryValue (r 0) x).re) ∧
      (∀ x < e.uL, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re) ∧
      (∀ x ∈ e.interval 1, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re) := by
  obtain ⟨r,hra,_,_,hrq,hri⟩ := exists_upper_node_enumeration h
  obtain ⟨σ,hs,hconj,hbeta⟩ := left_band_sorted_with_beta_order h r hra hrq hri
  let s : Fin 4 → ℂ → ℂ := fun i => r (σ i)
  have hsa : ∀ i, AnalyticOnNhd ℂ (s i) {z | 0 < z.im} := fun i => hra (σ i)
  have hsq : ∀ i z, 0 < z.im → d.G (s i z) z=0 := fun i => hrq (σ i)
  have hsi : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => s i z) :=
    fun z hz hw => (hri z hz hw).comp σ.injective
  have hsm := sorted_infinity_marks h s hsa hsq hsi hs
  let π : Equiv.Perm (Fin 4) := (Equiv.swap 0 1*Equiv.swap 1 2)*Equiv.swap 1 3
  let R : Fin 4 → ℂ → ℂ := fun i => s (π i)
  have hp (i : Fin 4) :
      (![0,-AlgebraicData.a1 P,-AlgebraicData.beta P,-AlgebraicData.beta P] : Fin 4 → ℝ) (π i)=
      (![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) i := by
    fin_cases i <;> norm_num [π,Equiv.Perm.mul_apply,Equiv.swap_apply_def]
  refine ⟨R,fun i => hsa (π i),fun i => hsq (π i),
    fun z hz hw => (hsi z hz hw).comp π.injective,?_,?_,?_,?_,?_⟩
  · intro i
    simpa only [hp i] using hsm (π i)
  · intro x hx i
    have hh := hconj x hx (π i)
    have he : Equiv.swap 0 1 (π i)=π (Equiv.swap 0 2 i) := by
      fin_cases i <;> norm_num [π,Equiv.Perm.mul_apply,Equiv.swap_apply_def]
    simpa only [he] using hh
  · intro x hx
    have hh := hs x hx (show (0 : Fin 4) < 1 by decide)
    simpa [R,s,π,Equiv.Perm.mul_apply,Equiv.swap_apply_def] using hh
  · intro x hx
    have hh := hs x hx (show (2 : Fin 4) < 3 by decide)
    simpa [R,s,π,Equiv.Perm.mul_apply,Equiv.swap_apply_def] using hh
  · intro x hx
    simpa [R,s,π,Equiv.Perm.mul_apply,Equiv.swap_apply_def] using hbeta x hx

theorem exists_infinity_upper_beta_ordered {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) :
    ∃ r : Fin 4 → ℂ → ℂ,
      (∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im}) ∧
      (∀ i z, 0 < z.im → d.G (r i z) z=0) ∧
      (∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z)) ∧
      (∀ i, Tendsto (fun z : ℂ => z*r i z) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
        (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) i : ℂ))) ∧
      (∀ x ∈ e.interval 1, ∀ i, star (boundaryValue (r i) x)=boundaryValue (r (Equiv.swap 0 2 i)) x) ∧
      (∀ x < e.uL, (boundaryValue (r 2) x).re < (boundaryValue (r 0) x).re) ∧
      (∀ x < e.uL, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re) := by
  obtain ⟨r,hra,hrq,hri,hm,hc,ho,hb,_⟩ := exists_infinity_upper_left_band_ordered h
  exact ⟨r,hra,hrq,hri,hm,hc,ho,hb⟩


theorem exists_infinity_upper_ordered {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) :
    ∃ r : Fin 4 → ℂ → ℂ,
      (∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im}) ∧
      (∀ i z, 0 < z.im → d.G (r i z) z=0) ∧
      (∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z)) ∧
      (∀ i, Tendsto (fun z : ℂ => z*r i z) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
        (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) i : ℂ))) ∧
      (∀ x ∈ e.interval 1, ∀ i, star (boundaryValue (r i) x)=boundaryValue (r (Equiv.swap 0 2 i)) x) ∧
      (∀ x < e.uL, (boundaryValue (r 2) x).re < (boundaryValue (r 0) x).re) := by
  obtain ⟨r,hra,hrq,hri,hm,hc,ho,_⟩ := exists_infinity_upper_beta_ordered h
  exact ⟨r,hra,hrq,hri,hm,hc,ho⟩

theorem exists_infinity_upper {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) :
    ∃ r : Fin 4 → ℂ → ℂ,
      (∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im}) ∧
      (∀ i z, 0 < z.im → d.G (r i z) z=0) ∧
      (∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z)) ∧
      (∀ i, Tendsto (fun z : ℂ => z*r i z) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
        (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) i : ℂ))) ∧
      (∀ x ∈ e.interval 1, ∀ i, star (boundaryValue (r i) x)=boundaryValue (r (Equiv.swap 0 2 i)) x) := by
  obtain ⟨r,hra,hrq,hri,hm,hc,_⟩ := exists_infinity_upper_ordered h
  exact ⟨r,hra,hrq,hri,hm,hc⟩

#print axioms exists_infinity_upper_left_band_ordered
#print axioms exists_infinity_upper_beta_ordered
#print axioms exists_infinity_upper_ordered

#print axioms exists_infinity_upper
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
