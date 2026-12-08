module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Weighted.Division
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Range
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.WeightedProof
open Fast.Packing

theorem balanced_cons (w : ℕ) (hw : 0<w) (c tail : ℤ)
    (hc : |c|<((2^(w-1):ℕ):ℤ)) :
    ((c+2^w*tail+(2^w:ℤ)/2)%(2^w:ℤ)-(2^w:ℤ)/2)=c ∧
      (c+2^w*tail-c)/(2^w:ℤ)=tail := by
  have hpow : (2:ℤ)^w=2*2^(w-1) := by
    conv_lhs => rw [←Nat.sub_add_cancel (show 1≤w by omega),pow_succ]
    ring
  have hhalf : (2^w:ℤ)/2=2^(w-1) := by rw [hpow]; omega
  have hc' : |c|<(2:ℤ)^(w-1) := by exact_mod_cast hc
  have hlo : 0≤c+(2:ℤ)^(w-1) := by have hh:=abs_lt.mp hc'; omega
  have hhi : c+(2:ℤ)^(w-1)<(2:ℤ)^w := by have hh:=abs_lt.mp hc'; rw [hpow]; omega
  constructor
  · rw [hhalf]
    have he : c+2^w*tail+2^(w-1)=(c+2^(w-1))+2^w*tail := by ring
    rw [he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hlo hhi]
    ring
  · have he : c+2^w*tail-c=2^w*tail := by ring
    rw [he,Int.mul_ediv_cancel_left _ (by positivity : (2^w:ℤ)≠0)]

def packedPair (w : ℕ) (cs : List (ℤ×ℤ)) : ℤ×ℤ :=
  (packInt (2^w) (cs.map Prod.fst),packInt (2^w) (cs.map Prod.snd))

theorem weighted_cons (w pole total precision : ℕ) (hn : ℤ) (hd index : ℕ)
    (c : ℤ×ℤ) (cs : List (ℤ×ℤ)) (hw : 0<w)
    (hc : |c.1|<((2^(w-1):ℕ):ℤ) ∧ |c.2|<((2^(w-1):ℕ):ℤ)) :
    Kernel.weighted w pole total precision hn hd (cs.length+1) index
      (packedPair w (c::cs)).1 (packedPair w (c::cs)).2 =
    (roundedTerm pole total precision hn hd index c.1+
       (Kernel.weighted w pole total precision hn hd cs.length (index+1) (packedPair w cs).1 (packedPair w cs).2).1,
     roundedTerm pole total precision hn hd index c.2+
       (Kernel.weighted w pole total precision hn hd cs.length (index+1) (packedPair w cs).1 (packedPair w cs).2).2) := by
  have hr := balanced_cons w hw c.1 (packInt (2^w) (cs.map Prod.fst)) hc.1
  have hi := balanced_cons w hw c.2 (packInt (2^w) (cs.map Prod.snd)) hc.2
  simp only [packedPair,List.map_cons,packInt,Kernel.weighted]
  rw [hr.1,hi.1,hr.2,hi.2]
  by_cases hk : ((index:ℤ)-(pole:ℤ))%2=0 <;> simp [roundedTerm,hk]

end CatalanCore.Uniform.Decay.Machine.Direct.WeightedProof
