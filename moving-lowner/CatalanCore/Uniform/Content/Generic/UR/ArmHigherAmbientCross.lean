module
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherAmbientDigits
public import CatalanCore.Uniform.Content.Generic.UR.GaussFieldInt
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerPrime
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL

theorem armHigherAmbientCross_of_prefix {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (z : K)
    (ω ν a b : ℕ) (hSupport : armHigherStructuredSupport D)
    (hNodes : a*p+ω ≠ b*p+ν) (hP : v (p : K) = 1)
    (hDen : v (((b*p+ν : ℕ) : K) - ((a*p+ω : ℕ) : K)) = 0)
    (hRow : (1 : WithTop ℤ) ≤ v ((p : K)^armHigherOrder D *
      (armHigherNativePrefix D M n false (a*p+ω) : K) -
      (armHigherPrefixDigit D M u x ((ω : ℚ)/n) a false false : K)))
    (hCol : (1 : WithTop ℤ) ≤ v ((p : K)^armHigherOrder D *
      (armHigherNativePrefix D M n false (b*p+ν) : K) -
      (armHigherPrefixDigit D M u x ((ν : ℚ)/n) b false false : K))) :
    (2 : WithTop ℤ) ≤ v
      (armHigherBorderedAmbient D M n p Q z (a*p+ω) (b*p+ν) -
       (p : K)*((armHigherPrefixDigit D M u x ((ν : ℚ)/n) b false false : K) -
          (armHigherPrefixDigit D M u x ((ω : ℚ)/n) a false false : K)) /
          (((b*p+ν : ℕ) : K) - ((a*p+ω : ℕ) : K))) := by
  rw [armHigherBorderedAmbient_prefix D M n p Q z hSupport, if_neg hNodes]
  have he :
      (p : K)^(armHigherOrder D+1) *
        (((armHigherNativePrefix D M n false (b*p+ν) -
          armHigherNativePrefix D M n false (a*p+ω)) /
          (((b*p+ν : ℕ) : ℚ) - ((a*p+ω : ℕ) : ℚ)) : ℚ) : K) -
       (p : K)*((armHigherPrefixDigit D M u x ((ν : ℚ)/n) b false false : K) -
          (armHigherPrefixDigit D M u x ((ω : ℚ)/n) a false false : K)) /
          (((b*p+ν : ℕ) : K) - ((a*p+ω : ℕ) : K)) =
      (p : K) * (((p : K)^armHigherOrder D *
        (armHigherNativePrefix D M n false (b*p+ν) : K) -
        (armHigherPrefixDigit D M u x ((ν : ℚ)/n) b false false : K)) -
        ((p : K)^armHigherOrder D *
        (armHigherNativePrefix D M n false (a*p+ω) : K) -
        (armHigherPrefixDigit D M u x ((ω : ℚ)/n) a false false : K))) /
          (((b*p+ν : ℕ) : K) - ((a*p+ω : ℕ) : K)) := by
    push_cast
    rw [pow_succ]
    ring
  rw [he, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_mul,
    AddValuation.map_inv, hDen, neg_zero, add_zero, hP]
  have hsub := v.map_le_sub hCol hRow
  rw [show (2 : WithTop ℤ) = 1 + 1 by norm_num]
  exact add_le_add le_rfl hsub

theorem armHigherAmbientLeading_of_prefix {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (z : K) (ω i j : ℕ) (hSupport : armHigherStructuredSupport D)
    (he : Q.probeDegree ≤ 1) (hp : (p : K) ≠ 0) (hP : v (p : K) = 1)
    (hz : 0 ≤ v z) (hd : i ≠ j → v ((j : K) - i) = 0)
    (hPrefix : ∀ r ∈ [i, j], ∀ derivative : Bool,
      (1 : WithTop ℤ) ≤ v
        ((p : K) ^ (armHigherOrder D + if derivative then 1 else 0) *
          (armHigherNativePrefix D M n derivative (r*p+ω) : K) -
          (armHigherPrefixDigit D M u x (armHigherCellMid I) r false derivative : K))) :
    (1 : WithTop ℤ) ≤ v
      (armHigherBorderedAmbient D M n p Q z (i*p+ω) (j*p+ω) -
        (armHigherPivotEntry D M u x Q I false i j).eval₂ (algebraMap ℚ K) z) := by
  rw [armHigherBorderedAmbient_prefix D M n p Q z hSupport]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    have h := hPrefix i (by simp) true
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with he | he
    · convert h using 1 <;> simp [armHigherPivotEntry, he] <;> ring
    · have hpz : (1 : WithTop ℤ) ≤ v ((p : K)*z) := by
        rw [AddValuation.map_mul, hP]
        have hh : (1 : WithTop ℤ) + 0 ≤ 1 + v z := add_le_add le_rfl hz
        simpa only [add_zero] using hh
      have hh := v.map_le_add h hpz
      convert hh using 1 <;> simp [armHigherPivotEntry, he] <;> ring
  · have hn : i*p+ω ≠ j*p+ω := by
      intro h
      have hmul := Nat.add_right_cancel h
      have hp0 : p ≠ 0 := by intro hh; simp [hh] at hp
      exact hij (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp0) hmul)
    rw [if_neg hn]
    have hden := hd hij
    have hd0 : (j : K)-i ≠ 0 := by
      intro h
      rw [h, AddValuation.map_zero] at hden
      exact WithTop.top_ne_coe hden
    have hform : (p : K)^(armHigherOrder D+1) *
        (((armHigherNativePrefix D M n false (j*p+ω) -
          armHigherNativePrefix D M n false (i*p+ω)) /
          (((j*p+ω : ℕ) : ℚ) - ((i*p+ω : ℕ) : ℚ)) : ℚ) : K) =
        ((p : K)^armHigherOrder D * (armHigherNativePrefix D M n false (j*p+ω) : K) -
          (p : K)^armHigherOrder D * (armHigherNativePrefix D M n false (i*p+ω) : K)) /
          ((j : K)-i) := by
      push_cast
      have hd' : (j : K)*p+ω-((i : K)*p+ω) = (p : K)*((j : K)-i) := by ring
      rw [hd', pow_succ]
      field_simp
      <;> ring
    rw [hform]
    simp only [armHigherPivotEntry, hij, ite_false, Polynomial.eval₂_C]
    change (1 : WithTop ℤ) ≤ v
      (((p : K)^armHigherOrder D * (armHigherNativePrefix D M n false (j*p+ω) : K) -
        (p : K)^armHigherOrder D * (armHigherNativePrefix D M n false (i*p+ω) : K)) / ((j : K)-i) -
        (((armHigherPrefixDigit D M u x (armHigherCellMid I) j false false -
          armHigherPrefixDigit D M u x (armHigherCellMid I) i false false) /
          ((j : ℚ)-i) : ℚ) : K))
    push_cast
    have heq :
      ((p : K)^armHigherOrder D * (armHigherNativePrefix D M n false (j*p+ω) : K) -
          (p : K)^armHigherOrder D * (armHigherNativePrefix D M n false (i*p+ω) : K)) /
          ((j : K)-i) -
      ((armHigherPrefixDigit D M u x (armHigherCellMid I) j false false : K) -
          (armHigherPrefixDigit D M u x (armHigherCellMid I) i false false : K)) /
          ((j : K)-i) =
      (((p : K)^armHigherOrder D * (armHigherNativePrefix D M n false (j*p+ω) : K) -
          (armHigherPrefixDigit D M u x (armHigherCellMid I) j false false : K)) -
        ((p : K)^armHigherOrder D * (armHigherNativePrefix D M n false (i*p+ω) : K) -
          (armHigherPrefixDigit D M u x (armHigherCellMid I) i false false : K))) /
          ((j : K)-i) := by ring
    rw [heq, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hden, neg_zero, add_zero]
    exact v.map_le_sub (by simpa using hPrefix j (by simp) false)
      (by simpa using hPrefix i (by simp) false)

/-- Formula metadata for the exact residue point, including a cut residue. -/
def armHigherAmbientPointCell (n ω : ℕ) : ArmHigherResidueCell :=
  ⟨(ω : ℚ)/n,(ω : ℚ)/n⟩

private theorem ambient_point_mid (n ω : ℕ) :
    armHigherCellMid (armHigherAmbientPointCell n ω) = (ω : ℚ)/n := by
  dsimp only [armHigherCellMid, armHigherAmbientPointCell]
  ring

private theorem ambient_node_unit {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) {p : ℕ} (hpv : PAdicVal v p)
    (w t : ℕ) (hResidue : w % p ≠ t % p) : v ((t : K)-w) = 0 := by
  have h : v (((t : ℤ)-w : ℤ) : K) = 0 := by
    apply translatedLownerInt_unit hpv
    intro hd
    have he := (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hd)).symm
    apply hResidue
    exact_mod_cast he
  simpa only [Int.cast_sub, Int.cast_natCast] using h

/-- All-residue raw P6 input from the analytic leading prefix producer.
The first native coefficients are exact quotients by p; no ideal first digit
is asserted at a boundary residue. -/
theorem armHigherAmbientCross_native (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape) (B : ℕ)
    (hSupport : armHigherStructuredSupport D) (he : Q.probeDegree ≤ 1)
    (hPrefix : ∀ (ω j : ℕ) (derivative : Bool), ω < p → j < p →
      j*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
      (1 : WithTop ℤ) ≤ GaussField.gaussVal p Unit
        ((p : GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0) *
          (armHigherNativePrefix D M n derivative (j*p+ω) : GaussField.GaussK p Unit) -
          (armHigherPrefixDigit D M (p%armConductor D) ((p : ℚ)/n) ((ω : ℚ)/n)
            j false derivative : GaussField.GaussK p Unit))) :
    let K := GaussField.GaussK p Unit
    let v := GaussField.gaussVal p Unit
    let ev := Polynomial.eval₂RingHom (algebraMap ℚ K) (betaGaussX p)
    (∀ (ω a b : ℕ), ω < p → a < p → b < p →
      a*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
      b*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
      (1 : WithTop ℤ) ≤ v
        (armHigherBorderedAmbient D M n p Q (betaGaussX p) (a*p+ω) (b*p+ω) -
          ev (armHigherPivotEntry D M (p%armConductor D) ((p : ℚ)/n) Q
            (armHigherAmbientPointCell n ω) false a b))) ∧
    (∀ (ω ν a b : ℕ), ω < p → ν < p → ω ≠ ν → a < p → b < p →
      a*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
      b*p+ν ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
      (2 : WithTop ℤ) ≤ v
        (armHigherBorderedAmbient D M n p Q (betaGaussX p) (a*p+ω) (b*p+ν) -
          (p : K)*((armHigherPrefixDigit D M (p%armConductor D) ((p : ℚ)/n)
            ((ν : ℚ)/n) b false false : K) -
            (armHigherPrefixDigit D M (p%armConductor D) ((p : ℚ)/n)
              ((ω : ℚ)/n) a false false : K)) /
              (((b*p+ν : ℕ) : K)-((a*p+ω : ℕ) : K)))) := by
  dsimp only
  have hp : p.Prime := Fact.out
  have hpv := gaussVal_padicVal p Unit
  have hP : GaussField.gaussVal p Unit (p : GaussField.GaussK p Unit) = 1 := by
    rw [hpv.nat p hp.pos, Nat.Prime.multiplicity_self]
    rfl
  constructor
  · intro ω a b hω ha hb hwa hwb
    apply armHigherAmbientLeading_of_prefix (GaussField.gaussVal p Unit) D M n p
      (p%armConductor D) ((p : ℚ)/n) Q (armHigherAmbientPointCell n ω)
      (betaGaussX p) ω a b hSupport he (Nat.cast_ne_zero.mpr hp.ne_zero) hP
      (translatedLownerGaussProbe_beta p).1
    · intro hab
      apply ambient_node_unit _ hpv a b
      simpa only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hab
    · intro r hr derivative
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simpa only [ambient_point_mid] using hPrefix ω _ derivative hω ha hwa
      · simpa only [ambient_point_mid] using hPrefix ω _ derivative hω hb hwb
  · intro ω ν a b hω hν hων ha hb hwa hwb
    have hres : (a*p+ω)%p ≠ (b*p+ν)%p := by
      simpa [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt hω,Nat.mod_eq_of_lt hν] using hων
    have hnodes : a*p+ω ≠ b*p+ν := by
      intro hh
      exact hres (congrArg (fun w : ℕ => w%p) hh)
    apply armHigherAmbientCross_of_prefix (GaussField.gaussVal p Unit) D M n p
      (p%armConductor D) ((p : ℚ)/n) Q (betaGaussX p) ω ν a b hSupport hnodes hP
      (ambient_node_unit _ hpv _ _ hres)
    · simpa using hPrefix ω a false hω ha hwa
    · simpa using hPrefix ν b false hν hb hwb

end CatalanCore.Uniform.Content.Generic.UR
