module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
open Set

 theorem coefficient_difference_bound {n m : ℕ} (index : Fin m→Bool→Fin n)
    (u x : Fin n→ℝ) (k : Fin m) :
    ‖coefficient index u k-coefficient index x k‖≤2*‖u-x‖ := by
  have hr : |u (index k false)-x (index k false)|≤‖u-x‖ := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (u-x) (index k false)
  have hi : |u (index k true)-x (index k true)|≤‖u-x‖ := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (u-x) (index k true)
  calc
    _ = ‖((u (index k false)-x (index k false) : ℝ) : ℂ)+
      ((u (index k true)-x (index k true) : ℝ) : ℂ)*Complex.I‖ := by
      congr 1
      unfold coefficient
      push_cast
      ring
    _ ≤ |u (index k false)-x (index k false)|+|u (index k true)-x (index k true)| := by
      simpa only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one] using
        norm_add_le (((u (index k false)-x (index k false) : ℝ) : ℂ))
          ((((u (index k true)-x (index k true) : ℝ) : ℂ))*Complex.I)
    _ ≤ _ := by linarith

private theorem coefficientSum_difference_bound {n m : ℕ} (index : Fin m→Bool→Fin n)
    (ks : List (Fin m)) (u x : Fin n→ℝ) (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) :
    ‖(ks.map fun k=>coefficient index u k*(t : ℂ)^k.val).sum-
      (ks.map fun k=>coefficient index x k*(t : ℂ)^k.val).sum‖≤(ks.length : ℝ)*2*‖u-x‖ := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hp : ‖(t : ℂ)^k.val‖≤1 := by
      rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact pow_le_one₀ ht.1 ht.2
    have hc : ‖coefficient index u k*(t : ℂ)^k.val-coefficient index x k*(t : ℂ)^k.val‖≤2*‖u-x‖ := by
      rw [← sub_mul,norm_mul]
      calc
        _ ≤ (2*‖u-x‖)*1 := mul_le_mul (coefficient_difference_bound index u x k) hp
          (norm_nonneg _) (by positivity)
        _ = _ := by ring
    simp only [List.map_cons,List.sum_cons]
    calc
      _ = ‖(coefficient index u k*(t : ℂ)^k.val-coefficient index x k*(t : ℂ)^k.val)+
        ((ks.map fun k=>coefficient index u k*(t : ℂ)^k.val).sum-
          (ks.map fun k=>coefficient index x k*(t : ℂ)^k.val).sum)‖ := by congr 1; ring
      _ ≤ ‖coefficient index u k*(t : ℂ)^k.val-coefficient index x k*(t : ℂ)^k.val‖+
        ‖(ks.map fun k=>coefficient index u k*(t : ℂ)^k.val).sum-
          (ks.map fun k=>coefficient index x k*(t : ℂ)^k.val).sum‖ := norm_add_le _ _
      _ ≤ 2*‖u-x‖+(ks.length : ℝ)*2*‖u-x‖ := add_le_add hc ih
      _ = _ := by simp only [List.length_cons]; push_cast; ring

/-- A uniform coefficient perturbation bound on the entire path, without t-subdivision. -/
theorem blockValue_difference_bound (L : Layout) (b : Block) (u x : Fin L.parameterCount→ℝ)
    (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) :
    ‖blockValue L b u t-blockValue L b x t‖≤2*(L.count b : ℝ)*‖u-x‖ := by
  have h := coefficientSum_difference_bound (L.index b) (List.finRange (L.count b)) u x t ht
  simpa only [List.length_finRange,blockValue,mul_comm (L.count b : ℝ) 2] using h

 theorem blockValue_continuous (L : Layout) (b : Block) :
    Continuous (fun p : (Fin L.parameterCount→ℝ)×ℝ=>blockValue L b p.1 p.2) := by
  unfold blockValue
  generalize List.finRange (L.count b)=ks
  induction ks with
  | nil => simpa using (continuous_const : Continuous (fun _ : (Fin L.parameterCount→ℝ)×ℝ=>(0 : ℂ)))
  | cons k ks ih =>
    have hc : Continuous (fun p : (Fin L.parameterCount→ℝ)×ℝ=>coefficient (L.index b) p.1 k*(p.2 : ℂ)^k.val) := by
      unfold coefficient
      fun_prop
    simpa only [List.map_cons,List.sum_cons] using hc.fun_add ih

end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients

