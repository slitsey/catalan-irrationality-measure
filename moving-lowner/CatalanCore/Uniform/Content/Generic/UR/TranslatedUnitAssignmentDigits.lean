module
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPolarNative
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPolarNative
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherEntryNative
import all CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedPolar
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open Finset HOL GaussField Copied

private theorem unitPoleDigit_eq_of_period (c : ℚ) (p degree N R : ℕ)
    (hp : 2≤p) (h : N/p=R/p) :
    poleDigit 1 c p degree N=poleDigit 1 c p degree R := by
  have hN : N/p*p+N%p=N := by
    simpa only [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div N p
  have hR : R/p*p+R%p=R := by
    simpa only [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div R p
  have hn := armHigherUnitPoleDigit_exact c p 0 degree (N%p) (N/p) hp
    (Nat.mod_lt N (by omega))
  have hr := armHigherUnitPoleDigit_exact c p 0 degree (R%p) (R/p) hp
    (Nat.mod_lt R (by omega))
  rw [hN] at hn
  rw [hR] at hr
  rw [hn,hr,h]

/-- On unit-only support the complete polar digit, at every order and
including the differentiated digit, is constant within one physical period. -/
private theorem native_unit_digit_eq_of_period
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p order : ℕ)
    (derivative : Bool) (t u : ℤ) (hp : 2≤p)
    (hUnit : ∀ a∈D.collectedTerms, a.1=1)
    (hPeriod : (t.toNat+armModeMoveAt M n 1)/p=(u.toNat+armModeMoveAt M n 1)/p) :
    translatedLownerPolarDigit (armNativePolarSource D) (armNativePolarParams D M n)
      0 p order derivative t =
    translatedLownerPolarDigit (armNativePolarSource D) (armNativePolarParams D M n)
      0 p order derivative u := by
  unfold translatedLownerPolarDigit
  simp only [native_geometry]
  congr 1
  apply List.map_congr_left
  rintro ⟨a,i⟩ hai
  have ha : a∈D.collectedTerms := by
    have hm := List.mem_map_of_mem (f := Prod.fst) hai
    simpa only [armNativePolarSource,List.zipIdx_map_fst] using hm
  have hs := hUnit a ha
  dsimp only
  by_cases ho : a.2.1=order
  · simp only [if_pos ho,native_move D M n hai,hs]
    simp only [bind_pure_comp]
    have hcast (N : ℕ) : ((Nat.cast <$> List.range N) : List ℤ) =
        (List.range N).map (fun k : ℕ => (k : ℤ)) := rfl
    rw [hcast (t.toNat+armModeMoveAt M n 1),
      hcast (u.toNat+armModeMoveAt M n 1),List.map_map,List.map_map]
    simp only [Function.comp_def,Int.cast_natCast]
    change poleDigit 1 (if derivative then -(order:ℚ)*a.2.2 else a.2.2)
        p (order+if derivative then 1 else 0) (t.toNat+armModeMoveAt M n 1) =
      poleDigit 1 (if derivative then -(order:ℚ)*a.2.2 else a.2.2)
        p (order+if derivative then 1 else 0) (u.toNat+armModeMoveAt M n 1)
    exact unitPoleDigit_eq_of_period _ _ _ _ _ hp hPeriod
  · simp only [if_neg ho]

private theorem native_unit_same_period_cost_zero
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (t u : ℤ) (hp : 2≤p) (he : t≠u) (hr : t%(p:ℤ)≠u%(p:ℤ))
    (hUnit : ∀ a∈D.collectedTerms, a.1=1)
    (hPeriod : (t.toNat+armModeMoveAt M n 1)/p=(u.toNat+armModeMoveAt M n 1)/p) :
    translatedLownerPolarCost (armNativePolarSource D) (armNativePolarParams D M n)
      0 p (armHigherOrder D) t u≤0 := by
  unfold translatedLownerPolarCost
  rw [if_neg he,if_neg hr,add_zero]
  apply foldl_max_upper _ _ _ le_rfl
  intro z hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  rw [native_unit_digit_eq_of_period D M n p j false t u hp hUnit hPeriod]
  simp

private theorem native_uneliminated_off_residue_cost
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p H : ℕ)
    (t u : ℤ) (he : t≠u) (hr : t%(p:ℤ)≠u%(p:ℤ)) :
    translatedLownerPolarCost (armNativePolarSource D) (armNativePolarParams D M n)
      0 p H t u≤H := by
  unfold translatedLownerPolarCost
  rw [if_neg he,if_neg hr,add_zero]
  apply foldl_max_upper _ _ _ (Nat.zero_le _)
  intro z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  have hb := Nat.le_of_lt_succ (List.mem_range.mp hj)
  split_ifs <;> omega

private theorem native_unit_zero_period_cost
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (t u : ℤ) (ht : 0≤t) (hu : 0≤u)
    (hUnit : ∀ a∈D.collectedTerms, a.1=1)
    (hT : t.toNat+armModeMoveAt M n 1<p)
    (hU : u.toNat+armModeMoveAt M n 1<p) :
    translatedLownerPolarCost (armNativePolarSource D) (armNativePolarParams D M n)
      0 p (armHigherOrder D) t u≤0 := by
  have hz (z : ℤ) (hZ : z.toNat+armModeMoveAt M n 1<p) (j : ℕ) (d : Bool) :
      translatedLownerPolarDigit (armNativePolarSource D) (armNativePolarParams D M n)
        0 p j d z=0 := by
    apply native_digit_zero D M n p j d z
    intro a ha _ k hk
    rw [hUnit a ha] at hk ⊢
    exact unit_prefix_no_pole p k _ hZ hk
  unfold translatedLownerPolarCost
  by_cases he : t=u
  · rw [if_pos he]
    apply foldl_max_upper _ _ _ le_rfl
    intro b hb
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    simp only [hz t hT,ne_self_iff_false,ite_false,le_refl]
  · rw [if_neg he,if_neg (native_low_residue_ne M n p t u ht hu he hT hU),add_zero]
    apply foldl_max_upper _ _ _ le_rfl
    intro b hb
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    simp only [hz t hT,hz u hU,ne_self_iff_false,ite_false,le_refl]

/-- The complete uneliminated unit weight law on actual native labels.
The period-zero exception includes diagonal entries. -/
private theorem native_unit_cost_bound
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (t u : ℤ) (ht : 0≤t) (hu : 0≤u) (hp : 2≤p)
    (hUnit : ∀ a∈D.collectedTerms, a.1=1) :
    translatedLownerPolarCost (armNativePolarSource D) (armNativePolarParams D M n)
      0 p (armHigherOrder D) t u≤
      if (t.toNat+armModeMoveAt M n 1)/p=0 ∧ (u.toNat+armModeMoveAt M n 1)/p=0 then 0
      else if t%(p:ℤ)=u%(p:ℤ) then armHigherOrder D+1
      else if (t.toNat+armModeMoveAt M n 1)/p=(u.toNat+armModeMoveAt M n 1)/p then 0
      else armHigherOrder D := by
  split_ifs with hzero hres hperiod
  · have hT := Nat.mod_add_div (t.toNat+armModeMoveAt M n 1) p
    have hU := Nat.mod_add_div (u.toNat+armModeMoveAt M n 1) p
    rw [hzero.1,mul_zero,add_zero] at hT
    rw [hzero.2,mul_zero,add_zero] at hU
    have hTm := Nat.mod_lt (t.toNat+armModeMoveAt M n 1) (by omega : 0<p)
    have hUm := Nat.mod_lt (u.toNat+armModeMoveAt M n 1) (by omega : 0<p)
    apply native_unit_zero_period_cost D M n p t u ht hu hUnit <;> omega
  · exact polar_cost_upper _ _ _ _ _ _ _
  · have he : t≠u := by intro h; subst u; exact hres rfl
    exact native_unit_same_period_cost_zero D M n p t u hp he hres hUnit hperiod
  · have he : t≠u := by intro h; subst u; exact hres rfl
    exact native_uneliminated_off_residue_cost D M n p (armHigherOrder D) t u he hres

#print axioms native_unit_zero_period_cost
#print axioms native_unit_cost_bound

#print axioms unitPoleDigit_eq_of_period
#print axioms native_unit_digit_eq_of_period
#print axioms native_unit_same_period_cost_zero
#print axioms native_uneliminated_off_residue_cost
end CatalanCore.Uniform.Content.Generic.UR
