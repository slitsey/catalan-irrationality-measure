module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.FiniteFactorized
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.FiniteDoubleValue
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.RepeatedFiber
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ConjugateLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryRoots
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem finite_pair_profile_of_conjugation {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (b : Bool) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z))
    (I : Fin 9) {J : Set ℝ} (hJI : J ⊆ e.interval I) (hJ0 : ∀ x ∈ J, x ≠ 0)
    {a : ℝ} (hbase : (a : ℂ)=finitePole b) (ha : a ∈ closure J)
    (i j : Fin 4) (hij : i ≠ j)
    (hconj : ∀ x ∈ J, star (boundaryValue (r i) x)=boundaryValue (r j) x) :
    Tendsto (fun z : ℂ => (z-finitePole b)*r i z)
      (𝓝[{z : ℂ | 0 < z.im}] (finitePole b))
      (𝓝 (if b then (AlgebraicData.a2 P : ℂ)/2 else -(AlgebraicData.a3 P : ℂ))) ∧
    Tendsto (fun z : ℂ => (z-finitePole b)*r j z)
      (𝓝[{z : ℂ | 0 < z.im}] (finitePole b))
      (𝓝 (if b then (AlgebraicData.a2 P : ℂ)/2 else -(AlgebraicData.a3 P : ℂ))) := by
  obtain ⟨c,hc,hf⟩ := finite_residues_factorized h b r (fun i => (hra i).continuousOn) hrq hri
  have hl (k : Fin 4) : Tendsto (fun z : ℂ => (z-finitePole b)*r k z)
      (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (c k)) := by simpa only [hbase] using (hc k).2
  have hgr (k : Fin 4) (x : ℝ) (hx : x ∈ J) : HasUpperGerm (r k) x :=
    exists_upper_boundary_germ h I (hJI hx) (hJ0 x hx) (r k) (hra k) (hrq k)
  have hs : star (c i)=c i := by
    rcases finite_residue_values d b (hc i).1 with he|he|he <;> cases b <;> simp [he]
  have hlim := conjugate_profile_limits ha (hl i) (hl j) (hgr i) (hgr j)
    (fun _ _ => continuousAt_id.sub continuousAt_const)
    (fun x _ => by rw [← hbase]; simp) hconj
  have heq : c i=c j := hs.symm.trans hlim
  have hL : (if b then (2 : ℂ) else -1) ≠ 0 := by cases b <;> norm_num
  have hderiv := repeated_fiber_derivative hL c hf i j hij heq
  have hval := finite_multiple_residue_value h b (hc i).1 hderiv
  constructor
  · simpa only [hval] using (hc i).2
  · have hjval := heq.symm.trans hval
    simpa only [hjval] using (hc j).2

#print axioms finite_pair_profile_of_conjugation
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked