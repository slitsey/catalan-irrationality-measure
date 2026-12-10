module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.ChebyshevPowerSound
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Function

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct
open scoped BigOperators

theorem readIntegers_eq_offsetDigits (w n x : ℕ) : readIntegers w n x=offsetDigits w n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [readIntegers,offsetDigits,Nat.shiftRight_eq_div_pow,ih]

theorem symmetric_sum_fold (n : ℕ) (c b : ℕ → ℝ)
    (hsym : ∀ i<2*n+1, c (2*n-i)=c i) :
    (∑ i ∈ Finset.range (2*n+1), c i*b (((i:ℤ)-(n:ℤ)).natAbs))=
      c n*b 0+∑ j ∈ Finset.range n, (2*c (n+1+j))*b (j+1) := by
  have hlower : (∑ i ∈ Finset.range n, c i*b (((i:ℤ)-(n:ℤ)).natAbs))=
      ∑ j ∈ Finset.range n, c (n+1+j)*b (j+1) := by
    rw [← Finset.sum_range_reflect (fun i => c i*b (((i:ℤ)-(n:ℤ)).natAbs)) n]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j<n := Finset.mem_range.mp hj
    have hh := hsym (n-1-j) (by omega)
    rw [show 2*n-(n-1-j)=n+1+j by omega] at hh
    have ha : (((n-1-j:ℕ):ℤ)-(n:ℤ)).natAbs=j+1 := by
      rw [show ((n-1-j:ℕ):ℤ)-(n:ℤ)= -((j+1:ℕ):ℤ) by omega,Int.natAbs_neg,Int.natAbs_natCast]
    rw [← hh,ha]
  have hupper : (∑ j ∈ Finset.range (n+1), c (n+j)*b ((((n+j:ℕ):ℤ)-(n:ℤ)).natAbs))=
      c n*b 0+∑ j ∈ Finset.range n, c (n+1+j)*b (j+1) := by
    have hh : (∑ j ∈ Finset.range (n+1), c (n+j)*b ((((n+j:ℕ):ℤ)-(n:ℤ)).natAbs))=
        ∑ j ∈ Finset.range (n+1), c (n+j)*b j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [show ((n+j:ℕ):ℤ)-(n:ℤ)=(j:ℤ) by omega,Int.natAbs_natCast]
    rw [hh,Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm (∑ k ∈ Finset.range n, c (n+(k+1))*b (k+1))]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    congr 2 <;> omega
  have htwo : (∑ j ∈ Finset.range n, (2*c (n+1+j))*b (j+1))=
      2*(∑ j ∈ Finset.range n, c (n+1+j)*b (j+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [show 2*n+1=n+(n+1) by omega,Finset.sum_range_add,hlower,hupper,htwo]
  ring

theorem readIntegers_length (w n x : ℕ) : (readIntegers w n x).length=n := by
  rw [readIntegers_eq_offsetDigits,Packed.offsetDigits_length]

theorem getD_drop_int (cs : List ℤ) (n j : ℕ) : (cs.drop n).getD j 0=cs.getD (n+j) 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]

theorem positiveChebyshev_sum (p : Kernel.Poly) (hc : p.count=2*p.pole+1) (b : ℕ → ℝ) :
    (∑ i ∈ Finset.range (positiveChebyshev p).length,
      ((positiveChebyshev p).getD i 0:ℝ)*b i)=
    ((readIntegers p.width p.count p.packed.1).getD p.pole 0:ℝ)*b 0+
      ∑ j ∈ Finset.range p.pole,
        (2*((readIntegers p.width p.count p.packed.1).getD (p.pole+1+j) 0:ℝ))*b (j+1) := by
  let cs := readIntegers p.width p.count p.packed.1
  have hl : (cs.drop p.pole).length=p.pole+1 := by
    simp only [List.length_drop,cs,readIntegers_length,hc]
    omega
  cases hd : cs.drop p.pole with
  | nil => simp only [hd,List.length_nil] at hl; omega
  | cons a tail =>
    have ht : tail.length=p.pole := by simp only [hd,List.length_cons] at hl; omega
    have hhead : a=cs.getD p.pole 0 := by
      have hh := getD_drop_int cs p.pole 0
      simpa [hd] using hh
    have htail (j : ℕ) : tail.getD j 0=cs.getD (p.pole+1+j) 0 := by
      have hh := getD_drop_int cs p.pole (j+1)
      simpa only [hd,List.getD_cons_succ,show p.pole+(j+1)=p.pole+1+j by omega] using hh
    have hpos : positiveChebyshev p=a::tail.map (fun z => 2*z) := by
      change (match cs.drop p.pole with | [] => [] | a::t => a::t.map (fun z => 2*z))=_
      rw [hd]
    rw [hpos]
    simp only [List.length_cons,List.length_map,ht,Finset.sum_range_succ',
      List.getD_cons_zero,List.getD_cons_succ]
    rw [add_comm]
    congr 1
    · rw [hhead]
    · apply Finset.sum_congr rfl
      intro j hj
      have hm : (tail.map (fun z => 2*z)).getD j 0=2*tail.getD j 0 := by
        simpa using List.getD_map tail 0 (fun z : ℤ => 2*z) (n:=j)
      rw [hm,htail]
      push_cast
      rfl

#print axioms symmetric_sum_fold
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
