module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.AbsSum
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Circuit
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Norm

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

open Polynomial

private theorem sum_range_list (f : ℕ → ℕ) (s : ℕ) :
    ((List.range s).map f).sum = ∑ i ∈ Finset.range s, f i := by
  induction s with
  | zero => simp
  | succ s ih => simp [List.range_succ, Finset.sum_range_succ, ih]

 theorem polynomialMass_range (p : Polynomial GaussianInt) (s : ℕ) (hs : p.natDegree < s) :
    polynomialMass p = ∑ i ∈ Finset.range s, gaussianMass (p.coeff i) := by
  exact p.sum_over_range' (fun _ => rfl) s hs

/-- Two packed readouts give the exact Gaussian coefficient l1 majorant. -/
def packedMass (w s : ℕ) (z : GaussianInt) : ℕ :=
  packedAbsSum w s z.re + packedAbsSum w s z.im

 theorem packedMass_exact (w s : ℕ) (p : Polynomial GaussianInt)
    (hs : p.natDegree < s) (hc : polynomialMass p < 2^w) :
    packedMass w s (p.eval (2^(w+2) : GaussianInt)) = polynomialMass p := by
  let re := (List.range s).map fun i => (p.coeff i).re
  let im := (List.range s).map fun i => (p.coeff i).im
  have hsum : (re.map Int.natAbs).sum+(im.map Int.natAbs).sum = polynomialMass p := by
    simp only [re, im, List.map_map, Function.comp_def, sum_range_list]
    rw [← Finset.sum_add_distrib, polynomialMass_range p s hs]
    rfl
  have hr : ∀ c ∈ re, |c| < (2^w : ℕ) := by
    intro c h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact (coefficient_guard_of_mass w p hc i).1
  have hi : ∀ c ∈ im, |c| < (2^w : ℕ) := by
    intro c h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact (coefficient_guard_of_mass w p hc i).2
  have hpow : 2^(w+2) = 4*2^w := by ring
  have hp : 0 < 2^w := by positivity
  have hrs : (re.map Int.natAbs).sum < 2^(w+2)-1 := by omega
  have his : (im.map Int.natAbs).sum < 2^(w+2)-1 := by omega
  have hreal := packed_real p (2^(w+2)) s hs
  have himag := packed_imag p (2^(w+2)) s hs
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hreal himag
  unfold packedMass
  rw [hreal, himag]
  have hrex := packedAbsSum_exact w re hr hrs
  have himex := packedAbsSum_exact w im hi his
  simp only [re, im, List.length_map, List.length_range] at hrex himex
  rw [hrex, himex]
  exact hsum

/-- Choose a width from the scaled integer mass, avoiding low-64 hash collisions. -/
def magnitudeBits (cap : ℕ) : ℕ :=
  let w := (cap+1).log2+1
  if (w+2)%64=0 then w+1 else w

 theorem magnitudeBits_large (cap : ℕ) : cap < 2^(magnitudeBits cap) := by
  have h : cap+1 < 2^((cap+1).log2+1) := (Nat.log2_lt (by omega)).mp (by omega)
  dsimp only [magnitudeBits]
  split
  · exact (by omega : cap < 2^((cap+1).log2+1)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  · omega

 theorem magnitudeBits_off64 (cap : ℕ) : (magnitudeBits cap+2)%64 ≠ 0 := by
  dsimp only [magnitudeBits]
  split <;> omega

/-- One complete, integer-only coefficient readout of a circuit. -/
def circuitMass (e : Circuit) : ℕ :=
  let w := magnitudeBits e.cap
  packedMass w (e.degreeBound+1) (e.evaluate (RingHom.id _) (2^(w+2) : GaussianInt))

 theorem circuitMass_exact (e : Circuit) : circuitMass e = polynomialMass e.polynomial := by
  dsimp only [circuitMass]
  rw [Circuit.eval_exact]
  exact packedMass_exact _ _ _ (Nat.lt_succ_of_le e.degree_le)
    (e.mass_le.trans_lt (magnitudeBits_large e.cap))

 theorem circuitMass_bound (e : Circuit) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖e.evaluate GaussianInt.toComplex z‖ ≤ (circuitMass e : ℝ) := by
  rw [e.complex_exact, circuitMass_exact, polynomialMass_range _ (e.degreeBound+1) (Nat.lt_succ_of_le e.degree_le)]
  exact gaussian_eval_mass_range _ _ (Nat.lt_succ_of_le e.degree_le) z hz

end CatalanCore.Uniform.Decay.Machine.Fast.Packing



