module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightResiduals.CentreMass
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.JetCurve

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals
open Polynomial Set
open CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.Direct

 theorem representedCurve_norm_bound {bases : Powers} {width scale : ℕ} {p : Poly}
    {P : Polynomial GaussianInt} (hp : Encodes width p P) (hcheck : p.stateCheck width=true)
    (hs : 0<scale) (hd : 0<p.denominator.value bases) (s : ℝ) (hss : s∈Icc (0:ℝ) 1) :
    ‖representedCurve bases p P s‖≤(p.massUpper bases width scale:ℝ)/(scale:ℝ) := by
  obtain ⟨z,hz,he⟩ := unitCircle_representation (a:=(0:ℝ)) (h:=(1:ℝ)) (by norm_num) (by simpa using hss)
  have he' : (s:ℂ)=1/2+(z+z⁻¹)/4 := by simpa using he
  let f := polynomialValue bases p P
  have hreal : Realizes bases width p f := ⟨P,hp,fun _ _ => rfl⟩
  have h0 := hreal.norm_le_massUpper hd hs hcheck z hz
  have h1 := hreal.norm_le_massUpper hd hs hcheck z⁻¹ (by simp [hz])
  rw [representedCurve_average hp (show ∀ z : ℂ, ‖z‖=1 → f z=polynomialValue bases p P z from fun _ _ => rfl) s z hz he',norm_div]
  norm_num only [Complex.norm_ofNat]
  have hh := (norm_add_le (f z) (f z⁻¹)).trans (add_le_add h0 h1)
  linarith

 theorem jet_realFineBound {n : ℕ} {bases : Powers} {width scale : ℕ} {p : Jet}
    {f : (Fin n → ℝ) → ℂ → ℂ} (hp : p.Realizes n bases width scale f)
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d)
    (hS : 0<scale) (hcheck : p.fineCheck width=true)
    (η : Fin n → ℝ) (hη : ∀ i, |η i|≤1) (g : ℝ → ℂ)
    (hcoord : ∀ s∈Icc (0:ℝ) 1, ∀ z : ℂ, ‖z‖=1 →
      (s:ℂ)=1/2+(z+z⁻¹)/4 → f η z=g s)
    (s : ℝ) (hss : s∈Icc (0:ℝ) 1) :
    |(g s).re|≤(p.realFineBound bases width scale:ℝ)/(scale:ℝ) := by
  classical
  obtain ⟨P₀,P,hP₀,hP,hrem⟩ := jet_curve_remainder hp η hη g hcoord
  have hparts : p.centre.stateCheck width=true ∧ p.first.all (Poly.stateCheck width)=true := by
    simpa only [Jet.fineCheck,Bool.and_eq_true] using hcheck
  have hfirst (i : Fin n) : (hp.firstPoly i).stateCheck width=true := by
    apply List.all_eq_true.mp hparts.2
    rw [hp.first_eq]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  let C := representedCurve bases p.centre P₀ s
  let V : Fin n → ℂ := fun i => representedCurve bases (hp.firstPoly i) (P i) s
  let L := affineLinear V η
  have hC : |C.re|≤(p.centre.realMassUpper bases width scale:ℝ)/(scale:ℝ) :=
    representedCurve_real_bound hP₀ hparts.1 hS (Powers.value_pos bases _ ha hb hc hd) s hss
  have hV (i : Fin n) : ‖V i‖≤((hp.firstPoly i).massUpper bases width scale:ℝ)/(scale:ℝ) :=
    representedCurve_norm_bound (hP i) (hfirst i) hS (Powers.value_pos bases _ ha hb hc hd) s hss
  have hL : ‖L‖≤((p.first.map (Poly.massUpper bases width scale)).sum:ℕ)/(scale:ℝ) := by
    apply (norm_affineLinear_le V η hη).trans
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hV i)
    simpa [hp.first_eq,List.map_ofFn,List.sum_ofFn,Function.comp_def,Nat.cast_sum,Finset.sum_div] using hh
  have hE : ‖g s-C-L‖≤(p.bounds.remainder:ℝ)/(scale:ℝ) := hrem s hss
  have he : (g s).re=C.re+L.re+(g s-C-L).re := by simp only [Complex.sub_re]; ring
  calc
    _ = |C.re+L.re+(g s-C-L).re| := by rw [← he]
    _ ≤ |C.re|+|L.re|+|(g s-C-L).re| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |C.re|+‖L‖+‖g s-C-L‖ := by
      gcongr
      · exact Complex.abs_re_le_norm _
      · exact Complex.abs_re_le_norm _
    _ ≤ (p.centre.realMassUpper bases width scale:ℝ)/(scale:ℝ)+
        ((p.first.map (Poly.massUpper bases width scale)).sum:ℕ)/(scale:ℝ)+
          (p.bounds.remainder:ℝ)/(scale:ℝ) := add_le_add (add_le_add hC hL) hE
    _ = _ := by simp only [Jet.realFineBound,Nat.cast_add,add_div]

#print axioms jet_realFineBound
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals

