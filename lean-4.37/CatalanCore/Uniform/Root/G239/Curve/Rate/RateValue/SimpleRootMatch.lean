module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Identification

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Filter Topology Set

noncomputable def quarticValue (a : Fin 5 → ℂ) (z : ℂ) : ℂ :=
  a 0+a 1*z+a 2*z^2+a 3*z^3+a 4*z^4

/-- Two converging roots near a simple limiting root eventually coincide.
This works for a residue chart at zero, one, or infinity. -/
theorem eventually_eq_of_simple_quartic_limit
    {T : Type*} {l : Filter T} (a : T → Fin 5 → ℂ) (A : Fin 5 → ℂ)
    (x y : T → ℂ) (c : ℂ)
    (ha : ∀ j, Tendsto (fun t => a t j) l (𝓝 (A j)))
    (hx : Tendsto x l (𝓝 c)) (hy : Tendsto y l (𝓝 c))
    (hsimple : A 1+2*A 2*c+3*A 3*c^2+4*A 4*c^3≠0)
    (hqx : ∀ᶠ t in l, quarticValue (a t) (x t)=0)
    (hqy : ∀ᶠ t in l, quarticValue (a t) (y t)=0) :
    x=ᶠ[l] y := by
  let D : T → ℂ := fun t => a t 1+a t 2*(x t+y t)+
    a t 3*((x t)^2+x t*y t+(y t)^2)+
    a t 4*((x t)^3+(x t)^2*y t+x t*(y t)^2+(y t)^3)
  have hD : Tendsto D l (𝓝 (A 1+2*A 2*c+3*A 3*c^2+4*A 4*c^3)) := by
    have hh := (((ha 1).add ((ha 2).mul (hx.add hy))).add
      ((ha 3).mul (((hx.pow 2).add (hx.mul hy)).add (hy.pow 2)))).add
      ((ha 4).mul ((((hx.pow 3).add ((hx.pow 2).mul hy)).add
        (hx.mul (hy.pow 2))).add (hy.pow 3)))
    convert hh using 1 <;> first | rfl | ring
  have hn : ∀ᶠ t in l, D t≠0 := hD.eventually (eventually_ne_nhds hsimple)
  filter_upwards [hqx,hqy,hn] with t hxt hyt hnt
  have he : (x t-y t)*D t=0 := by
    dsimp [D]
    dsimp [quarticValue] at hxt hyt
    linear_combination hxt-hyt
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hnt)

/-- A residue-chart identification near infinity propagates over the entire path. -/
theorem sheet_eq_of_initial_eventual_label
    (Q : ℝ → ℂ → ℂ) (v u y : ℝ → ℂ) (r : ℝ)
    (hv : ContinuousOn v (Icc (0:ℝ) 1)) (hu : ContinuousOn u (Icc (0:ℝ) 1))
    (hy : ContinuousOn y (Ioo (0:ℝ) 1))
    (hinterior : ∀ s ∈ Icc (0:ℝ) 1, ‖u s-v s‖<r)
    (hroot : ∀ s ∈ Ioo (0:ℝ) 1, Q s (y s)=0)
    (hunique : ∀ s ∈ Icc (0:ℝ) 1, ∀ z, Q s z=0 → ‖z-v s‖≤r → z=u s)
    (heq : y=ᶠ[𝓝[>] 0] u) : ∀ s ∈ Ioo (0:ℝ) 1, y s=u s := by
  have hi : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo (0:ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)
  obtain ⟨s,hs,hlabel⟩ := (hi.and heq).exists
  apply CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.sheet_eq_of_one_interior_label
    Q v u y r s hs hv hu hy hinterior hroot hunique
  rw [hlabel]
  exact (hinterior s (Ioo_subset_Icc_self hs)).le

#print axioms eventually_eq_of_simple_quartic_limit
#print axioms sheet_eq_of_initial_eventual_label
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

