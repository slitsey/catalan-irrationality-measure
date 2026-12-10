module

public import CatalanCore.Uniform.Root.G239.Curve.IntegerSystemSound

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.IntegerSystem

theorem forall_left_of_forall2 {α β : Type*} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) (Q : α → Prop)
    (hQ : ∀ a b, R a b → Q a) : ∀ a ∈ xs, Q a := by
  induction h with
  | nil => simp
  | @cons a b xs ys hab h ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hQ _ _ hab
    · exact ih x hx

theorem forall2_getElemBang {α β : Type*} [Inhabited α] [Inhabited β]
    {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
    (i : ℕ) (hx : i<xs.length) (hy : i<ys.length) : R xs[i]! ys[i]! := by
  rw [getElem!_pos xs i hx,getElem!_pos ys i hy]
  exact h.get hx hy

theorem all_zip_getElemBang {α β : Type*} [Inhabited α] [Inhabited β]
    {n : ℕ} (xs : List α) (ys : List β) (p : α × β → Bool)
    (hx : xs.length=n) (hy : ys.length=n)
    (h : (List.zip xs ys).all p=true) (i : Fin n) : p (xs[i.val]!,ys[i.val]!)=true := by
  have hrel : List.Forall₂ (fun a b => p (a,b)=true) xs ys := by
    apply List.forall₂_iff_zip.mpr
    refine ⟨hx.trans hy.symm,?_⟩
    intro a b hab
    exact List.all_eq_true.mp h (a,b) hab
  exact forall2_getElemBang hrel i.val (by simpa [hx] using i.isLt)
    (by simpa [hy] using i.isLt)

theorem ofFn_getElemBang {α : Type*} [Inhabited α] {n : ℕ}
    (xs : List α) (hlen : xs.length=n) :
    List.ofFn (fun i : Fin n => xs[i.val]!)=xs := by
  subst n
  calc
    List.ofFn (fun i : Fin xs.length => xs[i.val]!) =
        List.ofFn (fun i : Fin xs.length => xs[i.val]) := by
      apply congrArg List.ofFn
      funext i
      exact getElem!_pos xs i.val i.isLt
    _=xs := List.ofFn_getElem

theorem dot_getElemBang {n : ℕ} (a b : List ℤ) (ha : a.length=n) (hb : b.length=n) :
    dot a b = ∑ i : Fin n, a[i.val]!*b[i.val]! := by
  calc
    dot a b = dot (List.ofFn (fun i : Fin n => a[i.val]!))
        (List.ofFn (fun i : Fin n => b[i.val]!)) := by
      exact congrArg₂ dot (ofFn_getElemBang a ha).symm (ofFn_getElemBang b hb).symm
    _=_ := dot_ofFn _ _

#print axioms ofFn_getElemBang
#print axioms dot_getElemBang
#print axioms all_zip_getElemBang

end CatalanCore.Uniform.Root.G239.Curve.IntegerSystem
