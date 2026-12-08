module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Weighted.Decode
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.WeightedProof

def exactSum (pole total : ℕ) (hn : ℤ) (hd : ℕ) : ℕ → List (ℤ×ℤ) → ℚ×ℚ
  | _,[] => (0,0)
  | index,c::cs =>
    let rest := exactSum pole total hn hd (index+1) cs
    (exactTerm pole total hn hd index c.1+rest.1,exactTerm pole total hn hd index c.2+rest.2)

theorem add_error {x X y Y r s : ℚ} (hx : |x-X|≤r) (hy : |y-Y|≤s) :
    |(x+y)-(X+Y)|≤r+s := by
  have he : (x+y)-(X+Y)=(x-X)+(y-Y) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem weighted_list_error (w pole total precision : ℕ) (hn : ℤ) (hd : ℕ)
    (cs : List (ℤ×ℤ)) (index : ℕ) (hw : 0<w) (hp : precision≤total) (hdpos : 0<hd)
    (hc : ∀c∈cs,|c.1|<((2^(w-1):ℕ):ℤ) ∧ |c.2|<((2^(w-1):ℕ):ℤ)) :
    |((Kernel.weighted w pole total precision hn hd cs.length index (packedPair w cs).1 (packedPair w cs).2).1:ℚ)/2^precision-
      (exactSum pole total hn hd index cs).1| ≤ (cs.length:ℚ)/2^precision ∧
    |((Kernel.weighted w pole total precision hn hd cs.length index (packedPair w cs).1 (packedPair w cs).2).2:ℚ)/2^precision-
      (exactSum pole total hn hd index cs).2| ≤ (cs.length:ℚ)/2^precision := by
  induction cs generalizing index with
  | nil => simp [Kernel.weighted,exactSum]
  | cons c cs ih =>
    have hcc := hc c (by simp)
    have htail : ∀c∈cs,|c.1|<((2^(w-1):ℕ):ℤ) ∧ |c.2|<((2^(w-1):ℕ):ℤ) :=
      fun c hc'=>hc c (by simp [hc'])
    have ht := ih (index+1) htail
    have hr := term_round_error pole total precision hn hd index c.1 hp hdpos
    have hi := term_round_error pole total precision hn hd index c.2 hp hdpos
    have her := add_error hr ht.1
    have hei := add_error hi ht.2
    have hb : (1:ℚ)/2^precision+(cs.length:ℚ)/2^precision=((cs.length+1:ℕ):ℚ)/2^precision := by
      push_cast
      ring
    rw [hb] at her hei
    simp only [List.length_cons]
    rw [weighted_cons w pole total precision hn hd index c cs hw hcc]
    simpa only [exactSum,Int.cast_add,add_div] using And.intro her hei

#print axioms weighted_list_error
end CatalanCore.Uniform.Decay.Machine.Direct.WeightedProof
