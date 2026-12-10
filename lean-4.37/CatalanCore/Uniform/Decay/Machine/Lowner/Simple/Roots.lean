module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Factor
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Set

/-- Rational input to the common intermediate-value certificate. -/
structure RootBracket (p : Parameters) where
  lo : ℚ
  hi : ℚ
  ordered : lo ≤ hi
  left : p.cubicQ lo ≤ 0
  right : 0 ≤ p.cubicQ hi

theorem cubic_cast (p : Parameters) (s : ℚ) : p.cubic (s:ℝ) = (p.cubicQ s:ℝ) := by
  simp [Parameters.cubic,Parameters.cubicQ]

theorem root_exists (p : Parameters) (b : RootBracket p) :
    ∃ s : ℝ, s ∈ Icc (b.lo:ℝ) b.hi ∧ p.cubic s=0 := by
  have hc : Continuous p.cubic := by unfold Parameters.cubic; fun_prop
  apply intermediate_value_Icc (by exact_mod_cast b.ordered) hc.continuousOn
  constructor
  · rw [cubic_cast]
    exact_mod_cast b.left
  · rw [cubic_cast]
    exact_mod_cast b.right

namespace Rows

def row11 : Parameters := ⟨1/14,45/211,by norm_num,by norm_num⟩
def row15 : Parameters := ⟨13/147,1/5,by norm_num,by norm_num⟩
def row2 : Parameters := ⟨26/255,59/232,by norm_num,by norm_num⟩

def row11Bracket : RootBracket row11 where
  lo := 783026027773512428817840/10^24
  hi := 783026027773512428817841/10^24
  ordered := by decide +kernel
  left := by decide +kernel
  right := by decide +kernel

def row15Bracket : RootBracket row15 where
  lo := 793735636709957691605708/10^24
  hi := 793735636709957691605709/10^24
  ordered := by decide +kernel
  left := by decide +kernel
  right := by decide +kernel

theorem row11_root : ∃ s : ℝ, s ∈ Icc (row11Bracket.lo:ℝ) row11Bracket.hi ∧ row11.cubic s=0 :=
  root_exists row11 row11Bracket

theorem row15_root : ∃ s : ℝ, s ∈ Icc (row15Bracket.lo:ℝ) row15Bracket.hi ∧ row15.cubic s=0 :=
  root_exists row15 row15Bracket
end Rows
#print axioms Rows.row11_root
#print axioms Rows.row15_root
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple
