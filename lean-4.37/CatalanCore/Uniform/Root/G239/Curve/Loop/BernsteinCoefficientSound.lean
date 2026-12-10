module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.BernsteinIntegerSound
public import CatalanCore.Uniform.Root.G239.Curve.Loop.BinomialRowSound
public import Mathlib.Data.List.GetD

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open scoped BigOperators

theorem binomialRow_zero (n count : ℕ) :
    binomialRow n count 0 1=List.ofFn (fun k : Fin count => n.choose k.val) := by
  simpa only [Nat.choose_zero_right,Nat.zero_add] using binomialRow_eq_ofFn n count 0

theorem binomialRow_getD (n count i : ℕ) :
    (binomialRow n count 0 1).getD i 0=if i<count then n.choose i else 0 := by
  rw [binomialRow_zero]
  by_cases hi : i<count
  · rw [if_pos hi,List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [List.getElem_ofFn]
  · rw [if_neg hi,List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)]

theorem bernsteinInteger_choose_sum (as : List ℤ) (N k D : ℕ) :
    bernsteinInteger as (binomialRow k (min as.length (k+1)) 0 1)
      ((binomialRow N as.length 0 1).map (fun d => D/d))=
      ∑ j ∈ Finset.range as.length, as.getD j 0*(Nat.choose k j:ℤ)*((D/Nat.choose N j:ℕ):ℤ)*2^j := by
  rw [bernsteinInteger_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjlt : j<as.length := Finset.mem_range.mp hj
  have hrow : (binomialRow k (min as.length (k+1)) 0 1).getD j 0=Nat.choose k j := by
    rw [binomialRow_getD]
    split_ifs with hh
    · rfl
    · have hk : k<j := by omega
      rw [Nat.choose_eq_zero_of_lt hk]
  have hweights : ((binomialRow N as.length 0 1).map (fun d => D/d)).getD j 0=D/Nat.choose N j := by
    have hh := List.getD_map (binomialRow N as.length 0 1) 0 (fun d => D/d) (n:=j)
    simpa only [Nat.div_zero,binomialRow_getD,hjlt,↓reduceIte] using hh
  rw [hrow,hweights]

theorem bernsteinInteger_div_denominator (as : List ℤ) (N k D : ℕ)
    (hN : as.length≤N+1) (hD : 0<D)
    (hdiv : ∀ j∈Finset.range as.length, Nat.choose N j ∣ D) :
    (bernsteinInteger as (binomialRow k (min as.length (k+1)) 0 1)
      ((binomialRow N as.length 0 1).map (fun d => D/d)):ℝ)/(D:ℝ)=
      ∑ j ∈ Finset.range as.length, (as.getD j 0:ℝ)*2^j*(Nat.choose k j:ℝ)/(Nat.choose N j:ℝ) := by
  rw [bernsteinInteger_choose_sum,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j≤N := by have := Finset.mem_range.mp hj; omega
  have hchoose : (Nat.choose N j:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hjN))
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]
  rw [Nat.cast_div (hdiv j hj) hchoose]
  field_simp [ne_of_gt (show (0:ℝ)<D by exact_mod_cast hD)]
  <;> ring

#print axioms bernsteinInteger_div_denominator
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
