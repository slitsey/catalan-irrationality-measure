module

public import CatalanCore.Uniform.Content.Generic.UR.RowCTCharacter
public import CatalanCore.Uniform.Content.Generic.UR.RowCTHankel
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! CT2, the rational layer decomposition and its step locations. -/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

def rowCtExtent (S : KroneckerTail) (m : ℕ) : ℕ := S.N*(2*m-2)

def rowCtLayerCount (S : KroneckerTail) (m p : ℕ) : ℕ := Nat.log p (rowCtExtent S m)

def rowCtDigitIndices (S : KroneckerTail) (p e k : ℕ) : Finset ℕ :=
  (Ico 1 (S.N*k+1)).filter (fun r => ¬p∣r ∧ p^e*r≤S.N*k)

def rowCtDigit (S : KroneckerTail) (p e k : ℕ) : ℚ :=
  ∑ r ∈ rowCtDigitIndices S p e k,S.char.value r/(r : ℚ)^S.s

private theorem rowCtChar_pow (S : KroneckerTail) (hS : S.Covers) {p : ℕ} (hp : 0<p) (e : ℕ) :
    S.char.value (p^e) = (S.char.value p)^e := by
  induction e with
  | zero => simp [rowCtChar_one S hS]
  | succ e ih => rw [pow_succ,rowCtChar_mul S hS (pow_pos hp _) hp,ih,pow_succ]

private theorem rowCtFactorization_sum (S : KroneckerTail) (hS : S.Covers)
    {p : ℕ} (hp : p.Prime) (e k : ℕ) :
    (∑ n ∈ (Ico 1 (S.N*k+1)).filter (fun n => n.factorization p=e),S.char.value n/(n : ℚ)^S.s) =
      (S.char.value p/(p : ℚ)^S.s)^e*rowCtDigit S p e k := by
  rw [rowCtDigit,mul_sum]
  symm
  refine sum_bij (fun r _ => p^e*r) ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hR,hpR,hbound⟩ := mem_filter.mp hr
    have hrpos : 0<r := (mem_Ico.mp hR).1
    have hpp : 0<p^e := pow_pos hp.pos _
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hpp hrpos,by omega⟩,?_⟩
    rw [Nat.factorization_mul hpp.ne' hrpos.ne',Finsupp.add_apply,Nat.factorization_pow_self hp,
      Nat.factorization_eq_zero_of_not_dvd hpR,add_zero]
  · intro r _ t _ h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h
  · intro n hn
    obtain ⟨hnI,hnE⟩ := mem_filter.mp hn
    have hn₀ : 0<n := (mem_Ico.mp hnI).1
    let r := ordCompl[p] n
    have hprod : p^e*r=n := by rw [← hnE]; exact Nat.ordProj_mul_ordCompl_eq_self n p
    refine ⟨r,mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.ordCompl_pos p hn₀.ne',?_⟩,
      Nat.not_dvd_ordCompl hp hn₀.ne',?_⟩,hprod⟩
    · exact (Nat.ordCompl_le n p).trans_lt (mem_Ico.mp hnI).2
    · rw [hprod]; exact Nat.lt_succ_iff.mp (mem_Ico.mp hnI).2
  · intro r hr
    have hrpos : 0<r := (mem_Ico.mp (mem_filter.mp hr).1).1
    rw [rowCtChar_mul S hS (pow_pos hp.pos _) hrpos,rowCtChar_pow S hS hp.pos,Nat.cast_mul,
      Nat.cast_pow,mul_pow,mul_div_mul_comm,div_pow,pow_right_comm (p : ℚ) e S.s]

/-- Theorem RC's input in rational coordinates, before mapping into the
Gauss field. The layer with index zero is the integral remainder. -/
theorem rowCtPrefix_layers (S : KroneckerTail) (hS : S.Covers)
    {p : ℕ} (hp : p.Prime) {m k : ℕ} (hk : k≤2*m-2) :
    rowCtPrefix S k = ∑ e ∈ range (rowCtLayerCount S m p+1),
      (S.char.value p/(p : ℚ)^S.s)^e*rowCtDigit S p e k := by
  have hmap (n : ℕ) (hn : n ∈ Ico 1 (S.N*k+1)) :
      n.factorization p ∈ range (rowCtLayerCount S m p+1) := by
    have hn₀ : 0<n := (mem_Ico.mp hn).1
    have hnle : n ≤ rowCtExtent S m :=
      (Nat.lt_succ_iff.mp (mem_Ico.mp hn).2).trans (Nat.mul_le_mul_left _ hk)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt
      ((Nat.ordProj_le p hn₀.ne').trans hnle)))
  unfold rowCtPrefix
  rw [← sum_fiberwise_of_maps_to hmap]
  exact sum_congr rfl fun e _ => rowCtFactorization_sum S hS hp e k

/-- For a positive numerator this is the first column-sum index where
the layer pole enters the finite prefix. -/
def rowCtStepIndex (N n : ℕ) : ℕ := (n-1)/N+1

theorem rowCtStepIndex_le {N n k : ℕ} (hN : 0<N) (hn : 0<n) :
    rowCtStepIndex N n ≤ k ↔ n≤N*k := by
  unfold rowCtStepIndex
  rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul hN,Nat.mul_comm k N]
  omega

def rowCtSteps (S : KroneckerTail) (m p e : ℕ) : Finset ℕ :=
  ((rowCtDigitIndices S p e (2*m-2)).filter (fun r => S.char.value r≠0)).image
    (fun r => rowCtStepIndex S.N (p^e*r))

/-- The first difference of the digit sequence is supported on the
paper's step set, including at positions shared by multiple poles. -/
theorem rowCtDigit_diff_zero (S : KroneckerTail) (hS : S.Covers)
    {p : ℕ} (hp : p.Prime) {m e k : ℕ} (hk : k+1≤2*m-2)
    (h : k+1∉rowCtSteps S m p e) : rowCtDigit S p e (k+1)-rowCtDigit S p e k=0 := by
  have hsub : rowCtDigitIndices S p e k ⊆ rowCtDigitIndices S p e (k+1) := by
    intro r hr
    obtain ⟨hrI,hrp,hrle⟩ := mem_filter.mp hr
    have hNk := Nat.mul_le_mul_left S.N (Nat.le_succ k)
    obtain ⟨hr₀, hrhi⟩ := mem_Ico.mp hrI
    exact mem_filter.mpr
      ⟨mem_Ico.mpr ⟨hr₀, hrhi.trans_le (Nat.succ_le_succ hNk)⟩, hrp, hrle.trans hNk⟩
  rw [rowCtDigit,rowCtDigit,sub_eq_zero]
  symm
  apply sum_subset hsub
  intro r hr hnot
  obtain ⟨hrI,hrp,hrle⟩ := mem_filter.mp hr
  have hpow : 1≤p^e := pow_pos hp.pos _
  have hNr : r≤p^e*r := by simpa only [one_mul] using Nat.mul_le_mul_right r hpow
  have hr₀ : 0<r := (mem_Ico.mp hrI).1
  have hnotle : ¬p^e*r≤S.N*k := by
    intro hle
    exact hnot (mem_filter.mpr ⟨mem_Ico.mpr ⟨hr₀,by omega⟩,hrp,hle⟩)
  have honset (i : ℕ) := rowCtStepIndex_le (k := i)
    hS.2.2.2.2.1 (Nat.mul_pos (pow_pos hp.pos e) hr₀)
  have hidx : rowCtStepIndex S.N (p^e*r)=k+1 := by
    have h₁ := (honset (k+1)).mpr hrle
    have h₀ : ¬ rowCtStepIndex S.N (p^e*r) ≤ k := fun hle => hnotle ((honset k).mp hle)
    omega
  have hzero : S.char.value r=0 := by
    by_contra hne
    apply h
    refine mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hrp,?_⟩,hne⟩,hidx⟩
    · have hNk := Nat.mul_le_mul_left S.N hk
      exact mem_Ico.mpr ⟨hr₀,by omega⟩
    · exact hrle.trans (Nat.mul_le_mul_left S.N hk)
  rw [hzero,zero_div]

end

end CatalanCore.Uniform.Content.Generic.UR
