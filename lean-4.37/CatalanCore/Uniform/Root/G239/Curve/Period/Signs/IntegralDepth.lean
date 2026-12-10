module
public import Mathlib
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.IntegralCheckDefs
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct
open Arithmetic

theorem compact_add_pole_le (bases : Powers) (width : ℕ) (p q : Poly) :
    (p.add bases width q).pole≤ max p.pole q.pole := by
  unfold Poly.add
  split
  · exact le_max_right _ _
  · split
    · exact le_max_left _ _
    · exact le_rfl

theorem compact_mul_pole_le (p q : Poly) : (p.mul q).pole≤ p.pole+q.pole := by
  unfold Poly.mul
  split
  · exact Nat.zero_le _
  · exact le_rfl

theorem integrandValue_pole_le (bases : Powers) (width : ℕ) (u v : Kernel.Poly) :
    (integrandValue bases width u v).pole≤1+max u.pole v.pole := by
  let a := (Poly.constant (-8,-16)).mul (Poly.halfCoordinate width)
  have ha : a.pole≤1 := compact_mul_pole_le _ _
  have hd : ((Poly.constant (6,0)).add bases width a).pole≤1 :=
    (compact_add_pole_le _ _ _ _).trans (max_le (by norm_num [Poly.constant]) ha)
  have hi : ((Poly.input width u ⟨1,0,0,1⟩).add bases width
      (Poly.input width v ⟨1,0,0,1⟩).neg).pole≤ max u.pole v.pole := compact_add_pole_le _ _ _ _
  exact (compact_mul_pole_le _ _).trans (add_le_add hd hi)

theorem integrandValue_length_le (bases : Powers) (width : ℕ) (u v : Kernel.Poly)
    (hu : u.pole≤255) (hv : v.pole≤255) :
    2^(integrandValue bases width u v).readDepth≤1024 := by
  let p := integrandValue bases width u v
  have hp : p.pole≤256 := (integrandValue_pole_le bases width u v).trans
    (by have hh := max_le hu hv; omega)
  have hdepth : p.readDepth≤10 := by
    unfold Poly.readDepth
    split
    · norm_num
    · have hn : 2*p.pole≠0 := by omega
      have hh := (Nat.log2_lt hn).mpr (show 2*p.pole<2^10 by norm_num; omega)
      omega
  calc
    2^p.readDepth≤2^10 := by gcongr
    _=1024 := by norm_num
#print axioms integrandValue_length_le
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
