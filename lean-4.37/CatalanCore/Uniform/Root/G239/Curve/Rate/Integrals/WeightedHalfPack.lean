module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.WeightedHalfBounds
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.PackedHalf

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.Fast.Packing
 theorem weightedHalfSum_pack (right : Bool) (width scale den pole : ℕ) (hw : 0<width)
    (cs : List ℤ) (index : ℕ)
    (hc : ∀ c∈cs, |c|<((2^(width-1):ℕ):ℤ)) :
    weightedHalfSum right width scale den pole cs.length index (packInt ((2^width:ℕ):ℤ) cs)=
      weightedRoundedCoefficients right scale den pole index cs := by
  have hpow : 2^width=2*2^(width-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1≤width by omega),pow_succ]
    ring
  have hbase : ((2^width:ℕ):ℤ)=2*((2^(width-1):ℕ):ℤ) := by exact_mod_cast hpow
  have hhalf : ((2^width:ℕ):ℤ)/2=((2^(width-1):ℕ):ℤ) := by rw [hbase]; omega
  have hk : (0:ℤ)<((2^(width-1):ℕ):ℤ) := by positivity
  induction cs generalizing index with
  | nil => rfl
  | cons a cs ih =>
    have ha := abs_lt.mp (hc a (by simp))
    have ht : ∀ c∈cs, |c|<((2^(width-1):ℕ):ℤ) := fun c h => hc c (by simp [h])
    have hread : ((packInt ((2^width:ℕ):ℤ) (a::cs)+((2^width:ℕ):ℤ)/2)%
        ((2^width:ℕ):ℤ)-((2^width:ℕ):ℤ)/2)=a := by
      simp only [packInt]
      rw [hbase]
      exact balanced_head _ _ _ hk ⟨ha.1.le,ha.2⟩
    have hquot : (packInt ((2^width:ℕ):ℤ) (a::cs)-a)/((2^width:ℕ):ℤ)=
        packInt ((2^width:ℕ):ℤ) cs := by
      simp only [packInt]
      rw [show a+((2^width:ℕ):ℤ)*packInt ((2^width:ℕ):ℤ) cs-a=
        ((2^width:ℕ):ℤ)*packInt ((2^width:ℕ):ℤ) cs by ring,
        Int.mul_ediv_cancel_left _ (by positivity : ((2^width:ℕ):ℤ)≠0)]
    simp only [List.length_cons,weightedHalfSum,hread,hquot,weightedRoundedCoefficients]
    rw [ih (index+1) ht]

#print axioms weightedHalfSum_pack
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
