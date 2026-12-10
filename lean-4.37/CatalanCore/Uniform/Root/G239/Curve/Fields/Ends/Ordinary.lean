module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.OrdinaryForms
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Meet

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem ordinary_end {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y)
    {L a R : ℝ} (hL : L < a) (hR : a < R) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham : a ≠ -1)
    (IL IR : Fin 9) (hIL : Ioo L a ⊆ e.interval IL) (hIR : Ioo a R ⊆ e.interval IR)
    (k l : Fin 4) (swapLeft : Bool)
    (hLk : Ends.sheet IL k = if swapLeft then l else k)
    (hLl : Ends.sheet IL l = if swapLeft then k else l)
    (hRk : Ends.sheet IR k = if swapLeft then k else l)
    (hRl : Ends.sheet IR l = if swapLeft then l else k)
    (hrest : ∀ q : Fin 4, q ≠ k → q ≠ l → Ends.sheet IL q = Ends.sheet IR q)
    (hbranch : ∃ r : ℂ, d.G r a = 0 ∧ d.Gy r a = 0 ∧ d.Gt r a ≠ 0) :
    MeetAt (1/2) a (y k) (y l) ∧ ∀ q : Fin 4, q ≠ k → q ≠ l → PoleAt 0 a (y q) := by
  obtain ⟨hform,hs⟩ := ordinary_end_forms h hy hL hR ha0 ha1 ham IL IR hIL hIR k l swapLeft hLk hLl hRk hRl
  have hPole (q : Fin 4) (hqk : q ≠ k) (hql : q ≠ l) : PoleAt 0 a (y q) :=
    hs q (Ends.sheet IL q) rfl (hrest q hqk hql).symm
  exact ⟨simple_branch_meet h hy ha0 ha1 ham k l hform hPole hbranch, hPole⟩

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
