module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Symbolic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Set

noncomputable def betaTime (m : ℕ) (t : ℝ) : ℝ := 1-(1-t)^m*(1+(m : ℝ)*t)
noncomputable def betaTipFactor : ℕ→ℝ→ℝ
  | 0,_ => 0
  | m+1,t => betaTipFactor m t+((m+1 : ℕ) : ℝ)*(1-t)^m

/-- The tip zero is always exactly quadratic; the remaining factor is polynomial. -/
theorem betaTime_factor (m : ℕ) (t : ℝ) : betaTime m t=t^2*betaTipFactor m t := by
  induction m with
  | zero => simp [betaTime,betaTipFactor]
  | succ m ih =>
    unfold betaTime at ih ⊢
    rw [betaTipFactor]
    push_cast
    rw [pow_succ]
    linear_combination ih

 theorem betaTipFactor_ge_one (m : ℕ) (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) :
    1≤betaTipFactor (m+1) t := by
  induction m with
  | zero => simp [betaTipFactor]
  | succ m ih =>
    rw [betaTipFactor]
    have hu : 0≤1-t := by linarith [ht.2]
    have hp : 0≤((m+1+1 : ℕ) : ℝ)*(1-t)^(m+1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu _)
    linarith

 theorem betaTime_mem_Ioo (m : ℕ) (hm : 0<m) {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) :
    betaTime m t∈Ioo (0 : ℝ) 1 := by
  have hs : 1≤betaTipFactor m t := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    exact betaTipFactor_ge_one k t ⟨ht.1.le,ht.2.le⟩
  have hp : 0<betaTime m t := by
    rw [betaTime_factor]
    exact mul_pos (sq_pos_of_pos ht.1) (by linarith)
  have hq : 0<(1-t)^m*(1+(m : ℝ)*t) := by
    apply mul_pos (pow_pos (by linarith [ht.2]) m)
    have hn : 0≤(m : ℝ)*t := mul_nonneg (Nat.cast_nonneg _) ht.1.le
    linarith
  exact ⟨hp,by unfold betaTime; linarith⟩

 theorem betaTime_hasDerivAt (m : ℕ) (hm : 0<m) (t : ℝ) :
    HasDerivAt (betaTime m) ((m : ℝ)*(m+1)*t*(1-t)^(m-1)) t := by
  have hbase : HasDerivAt (fun u : ℝ=>1-u) (-1) t :=
    by simpa using (hasDerivAt_id t).const_sub 1
  have hd := ((hbase.pow m).fun_mul (((hasDerivAt_id t).const_mul (m : ℝ)).const_add 1)).const_sub 1
  convert hd using 1
  · funext u; simp only [betaTime,Pi.pow_apply,id_eq]
  · have he : (1-t)^m=(1-t)^(m-1)*(1-t) := by
      rw [← pow_succ]
      congr 1
      omega
    simp only [Pi.pow_apply,id_eq]
    rw [he]
    norm_num only [id_eq,neg_mul,one_mul,mul_neg,neg_neg]
    ring

 theorem betaTime_sqrt (m : ℕ) (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) :
    Real.sqrt (betaTime m t)=t*Real.sqrt (betaTipFactor m t) := by
  rw [betaTime_factor,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq_eq_abs,abs_of_nonneg ht.1]

 theorem one_sub_betaTime_sqrt (k : ℕ) (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) :
    Real.sqrt (1-betaTime (2*k) t)=(1-t)^k*Real.sqrt (1+(2*k : ℕ)*t) := by
  have hu : 0≤1-t := by linarith [ht.2]
  unfold betaTime
  rw [sub_sub_cancel,pow_mul]
  rw [show ((1-t)^2)^k=((1-t)^k)^2 by rw [← pow_mul,← pow_mul,Nat.mul_comm 2 k]]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_nonneg (pow_nonneg hu k)]

end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals


