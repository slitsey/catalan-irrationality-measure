module

public import CatalanCore.Uniform.Content.Generic.UR.Classes
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Density bridge (1): the order of the breakpoint forms is constant on a break-free interval

For a node family `G` and a rational `x`-interval `[x₁, x₂]` free of `G.breaks` (`UR/Classes`), the order of
any two forms of `G.formFam` is the same at every point of the interval (`order_iff`), hence the maximum and
the minimum of a finite family of forms are attained by one form on the whole interval
(`exists_max_form`, `exists_min_form`), and the length `max 0 (min U - max L)` of an interval cut out by
forms is affine in `x` with rational coefficients on it (`IntervalSpec.len_affine`).  This is the affine
dependence of the type weights `W_s(x) = x · mass_s` of `UR/DensityModel` on a structural cell.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CatalanCore.Uniform.Content.Generic.UR

variable (G : NodeFamily)

/-- A break-free rational interval `[x₁, x₂]` with `0 < x₁`. -/
structure BFInt (G : NodeFamily) where
  x₁ : ℚ
  x₂ : ℚ
  pos : 0 < x₁
  le : x₁ ≤ x₂
  nb : ∀ x, x₁ ≤ x → x ≤ x₂ → x ∉ G.breaks

namespace BFInt

variable {G} (I : BFInt G)

/-- Membership. -/
def Mem (x : ℚ) : Prop := I.x₁ ≤ x ∧ x ≤ I.x₂

lemma mem_left : I.Mem I.x₁ := ⟨le_rfl, I.le⟩

lemma pos_of_mem {x : ℚ} (hx : I.Mem x) : 0 < x := lt_of_lt_of_le I.pos hx.1

/-- **The order of two forms of the family is constant on the interval.** -/
theorem order_iff {f g : Form} (hf : f ∈ G.formFam) (hg : g ∈ G.formFam) {x x' : ℚ} (hx : I.Mem x)
    (hx' : I.Mem x') : f.eval x ≤ g.eval x ↔ f.eval x' ≤ g.eval x' := by
  have key : ∀ {a b : ℚ}, I.Mem a → I.Mem b → a ≤ b →
      (f.eval a ≤ g.eval a → f.eval b ≤ g.eval b) ∧ (g.eval a < f.eval a → g.eval b < f.eval b) := by
    intro a b ha hb hab
    have hnb : ∀ y, a ≤ y → y ≤ b → y ∉ G.breaks := fun y h1 h2 => I.nb y (le_trans ha.1 h1) (le_trans h2 hb.2)
    exact ⟨fun h => G.eval_le_preserved (I.pos_of_mem ha) hab hnb hf hg h hab le_rfl,
      fun h => G.eval_lt_preserved (I.pos_of_mem ha) hab hnb hg hf h hab le_rfl⟩
  rcases le_total x x' with h | h
  · refine ⟨(key hx hx' h).1, fun h' => ?_⟩
    by_contra hc
    exact absurd ((key hx hx' h).2 (not_le.mp hc)) (not_lt.mpr h')
  · refine ⟨fun h' => ?_, (key hx' hx h).1⟩
    by_contra hc
    exact absurd ((key hx' hx h).2 (not_le.mp hc)) (not_lt.mpr h')

/-- The form of a nonempty finite family of forms attaining the maximum on the whole interval. -/
theorem exists_max_form (S : Finset Form) (hS : S.Nonempty) (hSf : ∀ f ∈ S, f ∈ G.formFam) :
    ∃ f₀ ∈ S, ∀ x, I.Mem x → ∀ f ∈ S, f.eval x ≤ f₀.eval x := by
  obtain ⟨f₀, hf₀, hmax⟩ := S.exists_max_image (fun f => f.eval I.x₁) hS
  refine ⟨f₀, hf₀, fun x hx f hf => ?_⟩
  exact (I.order_iff (hSf f hf) (hSf f₀ hf₀) hx I.mem_left).2 (hmax f hf)

theorem exists_min_form (S : Finset Form) (hS : S.Nonempty) (hSf : ∀ f ∈ S, f ∈ G.formFam) :
    ∃ f₀ ∈ S, ∀ x, I.Mem x → ∀ f ∈ S, f₀.eval x ≤ f.eval x := by
  obtain ⟨f₀, hf₀, hmin⟩ := S.exists_min_image (fun f => f.eval I.x₁) hS
  refine ⟨f₀, hf₀, fun x hx f hf => ?_⟩
  exact (I.order_iff (hSf f₀ hf₀) (hSf f hf) hx I.mem_left).2 (hmin f hf)

end BFInt

/-- An interval cut out by forms: lower bounds `Ls`, upper bounds `Us` (both nonempty); its length at `x` is
`max 0 (min_{Us} - max_{Ls})`. -/
structure IntervalSpec where
  Ls : Finset Form
  Us : Finset Form
  hL : Ls.Nonempty
  hU : Us.Nonempty

namespace IntervalSpec

variable (σ : IntervalSpec)

/-- The lower end at `x`. -/
def lo (x : ℚ) : ℚ := σ.Ls.sup' σ.hL (fun f => f.eval x)

/-- The upper end at `x`. -/
def hi (x : ℚ) : ℚ := σ.Us.inf' σ.hU (fun f => f.eval x)

/-- The length at `x`. -/
def len (x : ℚ) : ℚ := max 0 (σ.hi x - σ.lo x)

lemma len_nonneg (x : ℚ) : 0 ≤ σ.len x := le_max_left _ _

/-- **The length is affine on a break-free interval**, with rational coefficients, when every form is in the
family. -/
theorem len_affine {G : NodeFamily} (I : BFInt G) (hLf : ∀ f ∈ σ.Ls, f ∈ G.formFam)
    (hUf : ∀ f ∈ σ.Us, f ∈ G.formFam) :
    ∃ A B : ℚ, ∀ x, I.Mem x → σ.len x = A + B * x := by
  obtain ⟨fL, hfL, hLmax⟩ := I.exists_max_form σ.Ls σ.hL hLf
  obtain ⟨fU, hfU, hUmin⟩ := I.exists_min_form σ.Us σ.hU hUf
  have hlo : ∀ x, I.Mem x → σ.lo x = fL.eval x := fun x hx =>
    le_antisymm (Finset.sup'_le _ _ fun f hf => hLmax x hx f hf) (Finset.le_sup' (fun f => f.eval x) hfL)
  have hhi : ∀ x, I.Mem x → σ.hi x = fU.eval x := fun x hx =>
    le_antisymm (Finset.inf'_le (fun f => f.eval x) hfU) (Finset.le_inf' _ _ fun f hf => hUmin x hx f hf)
  by_cases hd : fU.eval I.x₁ ≤ fL.eval I.x₁
  · refine ⟨0, 0, fun x hx => ?_⟩
    have : fU.eval x ≤ fL.eval x := (I.order_iff (hUf fU hfU) (hLf fL hfL) hx I.mem_left).2 hd
    rw [len, hlo x hx, hhi x hx]
    simp only [zero_add, zero_mul]
    exact max_eq_left (by linarith)
  · refine ⟨fU.u - fL.u, fU.v - fL.v, fun x hx => ?_⟩
    have : ¬ fU.eval x ≤ fL.eval x := fun h =>
      hd ((I.order_iff (hUf fU hfU) (hLf fL hfL) hx I.mem_left).1 h)
    rw [len, hlo x hx, hhi x hx]
    have h2 : 0 ≤ fU.eval x - fL.eval x := by linarith [not_le.mp this]
    rw [max_eq_right h2]
    simp only [Form.eval]
    ring

end IntervalSpec

end CatalanCore.Uniform.Content.Generic.UR
