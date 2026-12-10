module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.PathRoots
public import CatalanCore.Uniform.Root.G239.Curve.Sheet
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve
open Set Filter Topology

/-- Identification strictly before the node does not assume the sheet's value at the node. -/
theorem transformed_path_identification (input : RootInput)
    (hcheck : rootCheck unitBases 2048 unitScale unitNormalized familyParameterJets input=true)
    (hbU : input.approximation.bits=0) (hbJ : input.inverse.bits=0) (htrans : input.transformed=true)
    (t : NodeParameter) (r : ℂ → ℂ)
    (hcont : ContinuousOn (fun s : ℝ => r (cubicPath (familyData t).w s)) (Ioo 0 (1/2)))
    (hroot : ∀ s∈Ioo (0:ℝ) (1/2), (familyData t).G (r (cubicPath (familyData t).w s))
      (cubicPath (familyData t).w s)=0)
    (s0 : ℝ) (hs0 : s0∈Ioo (0:ℝ) (1/2))
    (hlabel : ‖(r (cubicPath (familyData t).w s0)-(familyData t).yw)/((s0-1/2:ℝ):ℂ)-
      inputFunction input.approximation s0‖≤1/(input.radiusDenominator:ℝ)) :
    ∃ u : Icc (0:ℝ) 1 → ℂ, Continuous u ∧ ∀ (s : ℝ) (hs : s∈Ioo (0:ℝ) (1/2)),
      r (cubicPath (familyData t).w s)=(familyData t).yw+((s-1/2:ℝ):ℂ)*u ⟨s,by constructor <;> linarith [hs.1,hs.2]⟩ := by
  obtain ⟨u,hu,hur⟩ := exists_path_root input hcheck hbU hbJ t
  let T := Ioo (0:ℝ) (1/2)
  letI : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Ioo
  let emb : T → Icc (0:ℝ) 1 := fun s => ⟨s.val,by constructor <;> linarith [s.property.1,s.property.2]⟩
  let v : T → ℂ := fun s => inputFunction input.approximation s.val
  let q : T → ℂ := fun s => (r (cubicPath (familyData t).w s.val)-(familyData t).yw)/((s.val-1/2:ℝ):ℂ)
  have hemb : Continuous emb := by fun_prop
  have hv : Continuous v := (inputFunction_continuous input.approximation).comp continuous_subtype_val
  have hq : Continuous q := by
    have hc := continuousOn_iff_continuous_domRestrict.mp hcont
    exact (hc.sub continuous_const).div
      (Complex.continuous_ofReal.comp (continuous_subtype_val.sub continuous_const))
      (fun s => by exact_mod_cast (sub_ne_zero.mpr s.property.2.ne))
  have hqroot (s : T) : Program.horner (scalarOperations unitBases ((s.val-1/2:ℝ):ℂ)) (q s)
      (pathRootCoefficients input (familyData t) s.val)=0 := by
    have hn : ((s.val-1/2:ℝ):ℂ)≠0 := by exact_mod_cast (sub_ne_zero.mpr s.property.2.ne)
    have heq : (familyData t).yw+((s.val-1/2:ℝ):ℂ)*q s=r (cubicPath (familyData t).w s.val) := by
      dsimp only [q]
      have hc := div_mul_cancel₀ (r (cubicPath (familyData t).w s.val)-(familyData t).yw) hn
      linear_combination hc
    have hp := pathRoot_physical_identity input (familyData t) (familyData_nodes t) s.val (q s)
    simp only [htrans,↓reduceIte] at hp
    rw [heq,hroot s.val s.property] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left (pow_ne_zero 2 hn)
  have hstart : q ⟨s0,hs0⟩=u (emb ⟨s0,hs0⟩) :=
    (hur (emb ⟨s0,hs0⟩)).2.2 _ hlabel (hqroot ⟨s0,hs0⟩)
  have hall := sheet_eq_of_one_point
    (fun (s : T) z => Program.horner (scalarOperations unitBases ((s.val-1/2:ℝ):ℂ)) z
      (pathRootCoefficients input (familyData t) s.val))
    v (fun s => u (emb s)) q (1/(input.radiusDenominator:ℝ)) ⟨s0,hs0⟩ hv (hu.comp hemb) hq
    (fun s => (hur (emb s)).1) hqroot
    (fun s z hz hd => (hur (emb s)).2.2 z hd hz) hstart
  refine ⟨u,hu,?_⟩
  intro s hs
  have he := hall ⟨s,hs⟩
  have hn : ((s-1/2:ℝ):ℂ)≠0 := by exact_mod_cast (sub_ne_zero.mpr hs.2.ne)
  change (r (cubicPath (familyData t).w s)-(familyData t).yw)/((s-1/2:ℝ):ℂ)=_ at he
  have he' := (div_eq_iff hn).mp he
  linear_combination he'

theorem node_value_of_transformed_identification (t : NodeParameter) (r : ℂ → ℂ)
    (hr : ContinuousAt r (familyData t).w)
    (hid : ∃ u : Icc (0:ℝ) 1 → ℂ, Continuous u ∧
      ∀ (s : ℝ) (hs : s∈Ioo (0:ℝ) (1/2)),
        r (cubicPath (familyData t).w s)=(familyData t).yw+((s-1/2:ℝ):ℂ)*
          u ⟨s,by constructor <;> linarith [hs.1,hs.2]⟩) :
    r (familyData t).w=(familyData t).yw := by
  obtain ⟨u,hu,he⟩ := hid
  let U : ℝ → ℂ := fun s => u (projIcc 0 1 (by norm_num) s)
  have hU : Continuous U := hu.comp continuous_projIcc
  have hcoord : Continuous (fun s : ℝ => ((s-1/2:ℝ):ℂ)) := by fun_prop
  have hC : Continuous (fun s : ℝ => (familyData t).yw+((s-1/2:ℝ):ℂ)*U s) :=
    continuous_const.add (hcoord.mul hU)
  have hClim : Tendsto (fun s : ℝ => (familyData t).yw+((s-1/2:ℝ):ℂ)*U s)
      (𝓝[Ioo (0:ℝ) (1/2)] (1/2)) (𝓝 (familyData t).yw) := by
    simpa only [sub_self,Complex.ofReal_zero,zero_mul,add_zero] using
      (hC.tendsto (1/2)).mono_left
        (nhdsWithin_le_nhds : 𝓝[Ioo (0:ℝ) (1/2)] (1/2)≤𝓝 (1/2))
  have ht : Tendsto (fun s : ℝ => r (cubicPath (familyData t).w s))
      (𝓝[Ioo (0:ℝ) (1/2)] (1/2)) (𝓝 (r (familyData t).w)) := by
    have hp : Tendsto (cubicPath (familyData t).w) (𝓝 (1/2:ℝ)) (𝓝 (familyData t).w) := by
      simpa only [cubicPath_half] using (cubicPath_continuous (familyData t).w).tendsto (1/2)
    have hh := hr.tendsto.comp hp
    exact hh.mono_left nhdsWithin_le_nhds
  have heq : (fun s : ℝ => (familyData t).yw+((s-1/2:ℝ):ℂ)*U s)=ᶠ[𝓝[Ioo (0:ℝ) (1/2)] (1/2)]
      (fun s : ℝ => r (cubicPath (familyData t).w s)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsI : s∈Icc (0:ℝ) 1 := by constructor <;> linarith [hs.1,hs.2]
    dsimp only [U]
    rw [projIcc_of_mem _ hsI]
    exact (he s hs).symm
  haveI := right_nhdsWithin_Ioo_neBot (by norm_num : (0:ℝ)<1/2)
  exact tendsto_nhds_unique ht (hClim.congr' heq)

#print axioms node_value_of_transformed_identification
#print axioms transformed_path_identification
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
