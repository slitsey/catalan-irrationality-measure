module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Weighted.Loop
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Readout
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.WeightedProof
open Fast.Packing Polynomial

theorem exactSum_append (pole total : ℕ) (hn : ℤ) (hd index : ℕ)
    (xs ys : List (ℤ×ℤ)) :
    exactSum pole total hn hd index (xs++ys)=
      ((exactSum pole total hn hd index xs).1+(exactSum pole total hn hd (index+xs.length) ys).1,
       (exactSum pole total hn hd index xs).2+(exactSum pole total hn hd (index+xs.length) ys).2) := by
  induction xs generalizing index with
  | nil => simp [exactSum]
  | cons c cs ih =>
    simp only [List.cons_append,exactSum,ih,List.length_cons]
    have he : index+1+cs.length=index+(cs.length+1) := by omega
    rw [he]
    apply Prod.ext <;> simp only [Prod.fst,Prod.snd] <;> ring

theorem exactSum_range (pole total : ℕ) (hn : ℤ) (hd N index : ℕ) (coeff : ℕ→ℤ×ℤ) :
    exactSum pole total hn hd index ((List.range N).map coeff)=
      (∑j∈Finset.range N,exactTerm pole total hn hd (index+j) (coeff j).1,
       ∑j∈Finset.range N,exactTerm pole total hn hd (index+j) (coeff j).2) := by
  induction N generalizing index with
  | zero => simp [exactSum]
  | succ N ih =>
    simp [List.range_succ,exactSum_append,ih,Finset.sum_range_succ,exactSum]

/-- Componentwise error: one rounding unit per coefficient, not two units
for a complex L1 disk. The frozen checker selects exactly one component. -/
theorem kernel_weighted_error (P : Polynomial GaussianInt) (w depth pole total precision : ℕ)
    (hn : ℤ) (hd : ℕ) (hw : 0<w) (hp : precision≤total) (hdpos : 0<hd)
    (hdeg : P.natDegree<2^depth) (hcap : polynomialMass P<2^(w-2)) :
    |((Kernel.weighted w pole total precision hn hd (2^depth) 0
         (Packed.encode w P).1 (Packed.encode w P).2).1:ℚ)/2^precision-
       ∑j∈Finset.range (2^depth),exactTerm pole total hn hd j (P.coeff j).re| ≤ (2^depth:ℚ)/2^precision ∧
    |((Kernel.weighted w pole total precision hn hd (2^depth) 0
         (Packed.encode w P).1 (Packed.encode w P).2).2:ℚ)/2^precision-
       ∑j∈Finset.range (2^depth),exactTerm pole total hn hd j (P.coeff j).im| ≤ (2^depth:ℚ)/2^precision := by
  let cs := (List.range (2^depth)).map (fun j=>((P.coeff j).re,(P.coeff j).im))
  have hcap' : polynomialMass P<2^(w-1) :=
    hcap.trans_le (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : w-2≤w-1))
  have hc : ∀c∈cs,|c.1|<((2^(w-1):ℕ):ℤ) ∧ |c.2|<((2^(w-1):ℕ):ℤ) := by
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    exact coefficient_guard_of_mass (w-1) P hcap' j
  have hb := weighted_list_error w pole total precision hn hd cs 0 hw hp hdpos hc
  have hpack : packedPair w cs=Packed.encode w P := by
    apply Prod.ext
    · simpa only [packedPair,cs,List.map_map,Function.comp_def,Packed.encode,Nat.cast_pow,Nat.cast_ofNat]
        using (packed_real P (2^w) (2^depth) hdeg).symm
    · simpa only [packedPair,cs,List.map_map,Function.comp_def,Packed.encode,Nat.cast_pow,Nat.cast_ofNat]
        using (packed_imag P (2^w) (2^depth) hdeg).symm
  rw [hpack] at hb
  have hsum := exactSum_range pole total hn hd (2^depth) 0 (fun j=>((P.coeff j).re,(P.coeff j).im))
  change exactSum pole total hn hd 0 cs=_ at hsum
  rw [hsum] at hb
  simpa only [cs,List.length_map,List.length_range,zero_add,Nat.cast_pow,Nat.cast_ofNat] using hb

#print axioms kernel_weighted_error
end CatalanCore.Uniform.Decay.Machine.Direct.WeightedProof
