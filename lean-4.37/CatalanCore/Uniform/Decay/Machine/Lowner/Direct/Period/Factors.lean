module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.IVT
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteLift
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner.Integrals Set

/-- A finite product of moving real-root factors is continuous above the real axis. -/
theorem moving_realRootProduct_continuous {T : Type*} [TopologicalSpace T]
    (roots : List (T → ℝ)) (z : T → ℂ) (hz : Continuous z)
    (him : ∀ x,0<(z x).im) (hr : ∀ r∈roots,Continuous r) :
    Continuous (fun x => realRootProduct (roots.map (fun r => r x)) (z x)) := by
  induction roots with
  | nil => simpa [realRootProduct] using (continuous_const : Continuous (fun _ : T => (1:ℂ)))
  | cons r rs ih =>
    have hc : Continuous (fun x => Complex.sqrt (z x-(r x:ℂ))) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      apply sqrt_continuousAt_of_im_ne_zero
      · exact (hz.sub (Complex.continuous_ofReal.comp (hr r (by simp)))).continuousAt
      · simpa using ne_of_gt (him x)
    have ht := ih (fun r h => hr r (by simp [h]))
    simpa only [List.map_cons,realRootProduct,List.prod_cons] using hc.fun_mul ht

theorem sqrt_comp_continuous_of_re_nonneg {T : Type*} [TopologicalSpace T]
    (z : T → ℂ) (hz : Continuous z) (hre : ∀ x,0≤(z x).re) :
    Continuous (fun x => Complex.sqrt (z x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (Complex.continuousAt_sqrt (Or.inl (hre x))).comp hz.continuousAt

/-- The actual finite path remains in the upper half plane on the open interval. -/
theorem finite_path_im_pos (g : FiniteFactors) (hη : 0<g.η) (m : ℕ)
    {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) : 0<(g.path m s).im := by
  have hu : 0<1-s := by linarith [hs.2]
  have hf : 0<1+(m:ℝ)*s := by
    have hms := mul_nonneg (Nat.cast_nonneg m : (0:ℝ)≤m) hs.1.le
    linarith
  rw [FiniteFactors.path_im]
  apply mul_pos hη
  simpa only [betaTime,sub_sub_cancel] using mul_pos (pow_pos hu m) hf

#print axioms moving_realRootProduct_continuous
#print axioms finite_path_im_pos
end CatalanCore.Uniform.Decay.Machine.Direct
