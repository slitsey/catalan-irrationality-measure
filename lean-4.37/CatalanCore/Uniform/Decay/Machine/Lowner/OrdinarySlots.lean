module
public import CatalanCore.Uniform.Decay.Class.ClassDB1
public import CatalanCore.Decay.Confluent.Gas
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.Confluent CatalanCore.Decay.WeakGas
open scoped BigOperators

def falseSlotEmbedding (X : Type*) : X ↪ X × Bool := ⟨fun x => (x, false), fun _ _ h => congrArg Prod.fst h⟩
def falseSlots {X : Type*} (S : Finset X) : Finset (X × Bool) := S.map (falseSlotEmbedding X)

theorem mem_falseSlots {X : Type*} (S : Finset X) (s : X × Bool) :
    s ∈ falseSlots S ↔ s.1 ∈ S ∧ s.2 = false := by
  rw [falseSlots, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · intro h
    exact ⟨s.1, h.1, Prod.ext rfl h.2.symm⟩

@[simp] theorem falseSlots_card {X : Type*} (S : Finset X) : (falseSlots S).card = S.card := Finset.card_map _

theorem falseSlots_injective {X : Type*} : Function.Injective (falseSlots (X := X)) := by
  intro S T he
  ext x
  have hh := congrArg (fun A : Finset (X × Bool) => (x, false) ∈ A) he
  simpa only [mem_falseSlots, and_true] using (Iff.of_eq hh)

def falseSlotEquiv {X : Type*} (S : Finset X) : ↥(falseSlots S) ≃ ↥S where
  toFun s := ⟨s.val.1, (mem_falseSlots S s.val).mp s.2 |>.1⟩
  invFun s := ⟨(s.val, false), (mem_falseSlots S _).mpr ⟨s.2, rfl⟩⟩
  left_inv s := Subtype.ext (Prod.ext rfl ((mem_falseSlots S s.val).mp s.2).2.symm)
  right_inv _ := rfl

theorem falseSlots_subset {X : Type*} [DecidableEq X] {S Λ : Finset X} (hS : S ⊆ Λ) :
    falseSlots S ⊆ slotSites Λ ∅ := by
  intro s hs
  obtain ⟨hmem, hfalse⟩ := (mem_falseSlots S s).mp hs
  exact mem_slotSites.mpr ⟨hS hmem, Or.inl hfalse⟩

theorem falseSlots_nested {X : Type*} (S : Finset X) : Nested (falseSlots S) := by
  intro s hs he
  have hh := (mem_falseSlots S s).mp hs |>.2
  simp only [hh, Bool.false_eq_true] at he

def falsePartEquiv {X κ : Type} [Unique κ] (m : ℕ) (S : Finset X) :
    PartC (fun _ : κ => X) (fun _ => m) (fun _ => falseSlots S) ≃ Fin m ⊕ S where
  toFun a := (Equiv.refl (Fin m)).sumCongr (falseSlotEquiv S) a.2
  invFun a := ⟨default, ((Equiv.refl (Fin m)).sumCongr (falseSlotEquiv S)).symm a⟩
  left_inv := by
    intro ⟨k, a⟩
    have hk : k = default := Subsingleton.elim _ _
    subst k
    simp
  right_inv := by intro a; simp

theorem falsePart_point {X κ : Type} [Unique κ] (m : ℕ) (S : Finset X)
    (u : κ → Fin m → X) (a : PartC (fun _ : κ => X) (fun _ => m) (fun _ => falseSlots S)) :
    ptOfC u a = Sum.elim (u default) Subtype.val (falsePartEquiv (κ := κ) m S a) := by
  rcases a with ⟨k, a | a⟩ <;>
    have hk : k = default := Subsingleton.elim _ _ <;> subst k <;> rfl

theorem confC_falseSlots {X κ : Type} [Fintype κ] (m : ℕ) (S : Finset X)
    (a b : PartC (fun _ : κ => X) (fun _ => m) (fun _ => falseSlots S)) : ¬confC a b := by
  intro h
  obtain ⟨hne, k, s, s', rfl, rfl, he⟩ := h
  have hs : s = s' := Subtype.ext (Prod.ext he
    (((mem_falseSlots S s.val).mp s.2).2.trans ((mem_falseSlots S s'.val).mp s'.2).2.symm))
  exact hne (by rw [hs])

theorem falsePart_interaction {X κ : Type} [Fintype κ] [Unique κ] [DecidableEq κ] [DecidableEq X]
    (m : ℕ) (S : Finset X) (ε : ℝ) (point : X → ℂ) (u : κ → Fin m → X) :
    interactionConf ε confC
      (fun (_ : Fin 1) (_ : PartC (fun _ : κ => X) (fun _ => m) (fun _ => falseSlots S)) => (1 : ℝ))
      (fun _ a => point (ptOfC u a)) =
    interaction (fun (_ : Unit) (_ : Fin m ⊕ S) => (1 : ℝ))
      (fun _ => point ∘ Sum.elim (u default) Subtype.val) := by
  classical
  have hc : ∀ a b : PartC (fun _ : κ => X) (fun _ => m) (fun _ => falseSlots S), ¬confC a b :=
    confC_falseSlots m S
  have he : (fun a : PartC (fun _ : κ => X) (fun _ => m) (fun _ => falseSlots S) => point (ptOfC u a)) =
      (point ∘ Sum.elim (u default) Subtype.val) ∘ falsePartEquiv (κ := κ) m S := by
    funext a
    rw [falsePart_point m S u a]
    rfl
  simp only [interactionConf, hc, ite_false]
  change interaction (fun (_ : Fin 1) (_ : PartC (fun _ : κ => X) (fun _ => m) (fun _ => falseSlots S)) => (1 : ℝ))
    (fun _ a => point (ptOfC u a)) = _
  have hp : ∀ z : PartC (fun _ : κ => X) (fun _ => m) (fun _ => falseSlots S) → ℂ,
      interaction (fun (_ : Fin 1) _ => (1 : ℝ)) (fun _ => z) =
      interaction (fun (_ : Unit) _ => (1 : ℝ)) (fun _ => z) := by
    intro z
    simp only [interaction, Finset.univ_unique, Finset.prod_singleton]
  rw [hp, he]
  exact unit_interaction_equiv (falsePartEquiv (κ := κ) m S) _

end CatalanCore.Uniform.Decay.Machine.Lowner

