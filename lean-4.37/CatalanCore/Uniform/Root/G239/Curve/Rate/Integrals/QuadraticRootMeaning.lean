module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticRootCheck
public import CatalanCore.Uniform.Root.G239.Curve.Loop.TransformRelation
public import CatalanCore.Uniform.Root.G239.Curve.Loop.JetRepresentation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem quadraticRootTerms_relates {A B : Type*} {o : Operations A} {v : Operations B}
    {R : A → B → Prop} (h : o.Relates v R) {cs : List A} {ds : List B} {U J : A} {V K : B}
    (hcs : List.Forall₂ R cs ds) (hU : R U V) (hJ : R J K) :
    List.Forall₂ R (quadraticRootTerms o cs U J) (quadraticRootTerms v ds V K) := by
  have ht := h.shiftedQuartic hcs hU
  have hget (i : ℕ) := h.getD ht (h.integer 0) i
  unfold quadraticRootTerms
  exact .cons (h.normalize (h.mul hJ (hget 0)))
    (.cons (h.add (h.integer 1) (h.neg (h.mul hJ (h.normalize (hget 1)))))
      (.cons (h.mul hJ (hget 2)) (.cons (h.mul hJ (hget 3)) (.cons (h.mul hJ (hget 4)) .nil))))

theorem jetTotalBound_sound {n : ℕ} {bases : Powers} {width scale : ℕ} {p : Jet}
    {f : (Fin n → ℝ) → ℂ → ℂ} (h : p.Realizes n bases width scale f)
    (η : Fin n → ℝ) (hη : ∀ i,|η i|≤1) (z : ℂ) (hz : ‖z‖=1) :
    ‖f η z‖≤(jetTotalBound p : ℝ)/(scale : ℝ) := by
  have hc := h.centre_bound z hz
  have hl := (norm_affineLinear_le (fun i => h.firstFunction i z) η hη).trans (h.linear_bound z hz)
  have hr := h.remainder_bound η hη z hz
  have he : f η z=h.centreFunction z+affineLinear (fun i => h.firstFunction i z) η+
      (f η z-h.centreFunction z-affineLinear (fun i => h.firstFunction i z) η) := by ring
  calc
    ‖f η z‖≤‖h.centreFunction z+affineLinear (fun i => h.firstFunction i z) η‖+
        ‖f η z-h.centreFunction z-affineLinear (fun i => h.firstFunction i z) η‖ := by
      conv_lhs => rw [he]
      exact norm_add_le _ _
    _ ≤ (‖h.centreFunction z‖+‖affineLinear (fun i => h.firstFunction i z) η‖)+
        ‖f η z-h.centreFunction z-affineLinear (fun i => h.firstFunction i z) η‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by simpa only [jetTotalBound,Nat.cast_add,add_div] using add_le_add (add_le_add hc hl) hr

#print axioms jetTotalBound_sound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
