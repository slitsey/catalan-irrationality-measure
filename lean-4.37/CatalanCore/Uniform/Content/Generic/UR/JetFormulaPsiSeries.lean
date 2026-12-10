module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalPsiPrecise
public import CatalanCore.Uniform.Content.Generic.Eval.ZetaTable

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.Eval
open scoped BigOperators

private theorem recip_pow_le_telescope (q : ℝ) (hq : 1<q) (s : ℕ) :
    q⁻¹ ^ (s+2) ≤ (q-1)⁻¹ ^ (s+1) - q⁻¹ ^ (s+1) := by
  let a := (q-1)⁻¹
  let b := q⁻¹
  have hq0 : 0<q := zero_lt_one.trans hq
  have hq1 : 0<q-1 := sub_pos.mpr hq
  have ha : 0≤a := inv_nonneg.mpr hq1.le
  have hb : 0≤b := inv_nonneg.mpr hq0.le
  have hab : b≤a := inv_anti₀ hq1 (sub_le_self q zero_le_one)
  have hab' : b*b≤a-b := by
    have h : a-b=a*b := by
      dsimp [a,b]
      field_simp [hq0.ne',hq1.ne']
      ring
    exact h.symm ▸ mul_le_mul_of_nonneg_right hab hb
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hab s) ha
  have hpp := mul_le_mul_of_nonneg_right hab' (pow_nonneg hb s)
  change b^(s+2) ≤ a^(s+1)-b^(s+1)
  simp only [pow_succ]
  nlinarith only [hp,hpp]

private theorem shifted_zeta_tail (s M : ℕ) :
    (∑' n : ℕ, (((n+M : ℕ):ℝ)+7/2)⁻¹ ^ (s+2)) ≤
      ((M:ℝ)+5/2)⁻¹ ^ (s+1) := by
  let f := fun n : ℕ => ((((n+M : ℕ):ℝ)+7/2)⁻¹)^(s+2)
  let A := fun n : ℕ => (((n:ℝ)+M+5/2)⁻¹)^(s+1)
  have h n : f n≤A n-A (n+1) := by
    have hpos : (1:ℝ)<((n+M : ℕ):ℝ)+7/2 := by
      nlinarith only [Nat.cast_nonneg (α:=ℝ) (n+M)]
    have hz := recip_pow_le_telescope (((n+M : ℕ):ℝ)+7/2) hpos s
    unfold f A
    push_cast at hz ⊢
    convert hz using 2 <;> ring_nf
  have hA n : 0≤A n := by unfold A; positivity
  apply Real.tsum_le_of_sum_range_le (f:=f) (fun _ => by unfold f; positivity)
  intro n
  calc
    _ ≤ ∑ i ∈ Finset.range n, (A i-A (i+1)) :=
      Finset.sum_le_sum (fun i _ => h i)
    _ = A 0-A n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ,ih]; ring
    _ ≤ _ := by simpa [A] using sub_le_self (A 0) (hA n)

/-- A finite dyadic sum. The omitted positive tail is enclosed separately. -/
def shortZetaTicks (s scaledNumerator : ℕ) : ℕ → Iv
  | 0 => ⟨0,0⟩
  | n+1 =>
    let tick := scaledNumerator / (2*n+7)^s
    (shortZetaTicks s scaledNumerator n).add ⟨tick,(tick:ℤ)+1⟩

private theorem shortZetaTicks_sound (s T n : ℕ) :
    EncT T (shortZetaTicks s (T*2^s) n) (∑ i ∈ Finset.range n, ((i:ℝ)+7/2)⁻¹ ^ s) := by
  induction n with
  | zero => simp [shortZetaTicks,EncT]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    apply enc_add ih
    have hd : 0<(2*n+7)^s := by positivity
    let tick := (T*2^s) / (2*n+7)^s
    have hh := nat_div_bounds (T*2^s) ((2*n+7)^s) hd
    have he : ((T*2^s:ℕ):ℝ) / (((2*n+7)^s:ℕ):ℝ) =
        (((n:ℝ)+7/2)⁻¹)^s * T := by
      rw [term_eq]
      push_cast
      ring
    rw [he] at hh
    change (tick:ℝ) ≤ (((n:ℝ)+7/2)⁻¹)^s*T ∧
      (((n:ℝ)+7/2)⁻¹)^s*T ≤ (((tick:ℕ):ℤ)+1:ℤ)
    exact ⟨hh.1,by simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one] using hh.2.le⟩

def shortZetaBox (s p M : ℕ) : ClosedInterval :=
  let T := closedOddScale (p+9)
  let numerator := T*2^(s+2)
  let main := closedFromFixed T (shortZetaTicks (s+2) numerator M)
  main.add (0, ((M:ℚ)+5/2)⁻¹ ^ (s+1))

theorem shortZetaBox_sound (s p M : ℕ) : (shortZetaBox s p M).Has (zT (s+2)) := by
  let f := fun n : ℕ => (((n:ℝ)+7/2)⁻¹)^(s+2)
  let T := closedOddScale (p+9)
  have hf : Summable f := summable_zT (by omega)
  have hlo : (0:ℝ) ≤ ∑' n : ℕ, f (n+M) := tsum_nonneg fun _ => by unfold f; positivity
  have hhi := shifted_zeta_tail s M
  have hTail : ClosedInterval.Has (0,((M:ℚ)+5/2)⁻¹ ^ (s+1)) (∑' n : ℕ, f (n+M)) := by
    refine ⟨by simpa using hlo,?_⟩
    push_cast
    exact hhi
  have hMain := closedFromFixed_sound (closedOddScale_pos (p+9)) (shortZetaTicks_sound (s+2) T M)
  have h := ClosedInterval.has_add hMain hTail
  rw [hf.sum_add_tsum_nat_add M] at h
  exact h

/-- Low powers use the existing accelerated series. High powers use a short
direct sum. Later coefficients need less precision because the Horner
argument has absolute value at most one half. -/
def jetPsiCoefficient (p j : ℕ) : ClosedInterval :=
  if 10≤j then shortZetaBox j (p+5) (2^((p+12)/(j+1)))
  else closedZetaWide (j+2) (p+6-j)

theorem jetPsiCoefficient_sound (p j : ℕ) : (jetPsiCoefficient p j).Has (zT (j+2)) := by
  unfold jetPsiCoefficient
  split
  · exact shortZetaBox_sound _ _ _
  · exact closedZetaWide_sound (by omega) _

def jetPsiRows (p degree : ℕ) : ClosedTaylorRows :=
  ⟨(List.range degree).map (fun j => closedToFixed (closedPreciseTaylorScale p) (jetPsiCoefficient p j)),
    [],[]⟩

theorem jetPsiRows_sound (p degree : ℕ) :
    List.Forall₂ (EncT (closedPreciseTaylorScale p)) (jetPsiRows p degree).psi
      ((List.range degree).map (fun j => zT (j+2))) := by
  unfold jetPsiRows
  generalize List.range degree = xs
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons j xs ih =>
    exact List.Forall₂.cons (closedToFixed_sound (jetPsiCoefficient_sound p j)) ih

#print axioms jetPsiRows_sound
end CatalanCore.Uniform.Content.Generic.Eval

