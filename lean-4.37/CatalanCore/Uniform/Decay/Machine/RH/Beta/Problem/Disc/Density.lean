module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Root
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Defs

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex

theorem density_eq_div_root (p : Tuple) (z : ℂ) :
    density p z = (1-z)^(p.h+p.q)*z^(-(p.C-p.b+p.h))/root z := by
  unfold density root
  rw [show (-1/2:ℂ) = -(1/2:ℂ) by ring,Complex.cpow_neg]
  rfl

theorem one_sub_ne_zero_of_rootDomain {z : ℂ} (hz : z ∈ rootDomain) : 1-z ≠ 0 := by
  intro h
  have he : z = 1 := (sub_eq_zero.mp h).symm
  have hn := Complex.slitPlane_ne_zero hz
  simp [he] at hn

theorem density_continuousOn (p : Tuple) : ContinuousOn (density p) (rootDomain \ {0}) := by
  have hz : ∀ z ∈ rootDomain \ {0}, z ≠ 0 := fun z hz => by simpa using hz.2
  have h1 : ∀ z ∈ rootDomain \ {0}, 1-z ≠ 0 :=
    fun z hz => one_sub_ne_zero_of_rootDomain hz.1
  have ha : ContinuousOn (fun z : ℂ => (1-z)^(p.h+p.q)) (rootDomain \ {0}) :=
    (continuousOn_const.sub continuousOn_id).zpow₀ _ (fun z hz => Or.inl (h1 z hz))
  have hb : ContinuousOn (fun z : ℂ => z^(-(p.C-p.b+p.h))) (rootDomain \ {0}) :=
    continuousOn_id.zpow₀ _ (fun z h => Or.inl (hz z h))
  have he : density p = fun z => (1-z)^(p.h+p.q)*z^(-(p.C-p.b+p.h))/root z :=
    funext (density_eq_div_root p)
  rw [he]
  exact (ha.mul hb).div (root_continuousOn.mono (fun _ hz => hz.1))
    (fun _ hz => root_ne_zero hz.1)

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
