module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Helpers.Arm
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Helpers
open Lowner
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR

/-- One finite receipt for every allowed arithmetic parameter. Proof arguments
identify the actual carrier, while only literal choices are evaluated. -/
def choicesCheck {α : Type} (choices : List α)
    (designs : ∀p,p∈choices → ClassDRationalDesign) (table : List (Nat×Nat)) : Bool :=
  choices.attach.all (fun p => tableCheck (designs p.val p.property) table)

theorem choicesCheck_sound {α : Type} (choices : List α)
    (designs : ∀p,p∈choices → ClassDRationalDesign) (table : List (Nat×Nat))
    (hc : choicesCheck choices designs table=true) (p : α) (hp : p∈choices) :
    tableCheck (designs p hp) table=true :=
  List.all_eq_true.mp hc ⟨p,hp⟩ (by simp)

noncomputable def choicesEquiv {α : Type} (choices : List α)
    (designs : ∀p,p∈choices → ClassDRationalDesign)
    (hexact : ∀p hp j,((designs p hp).pole j).headError=0)
    (table : List (Nat×Nat)) (hc : choicesCheck choices designs table=true)
    (p : α) (hp : p∈choices) : Helper (designs p hp) ≃ Fin table.length :=
  equiv (designs p hp) (hexact p hp) table (choicesCheck_sound choices designs table hc p hp)

noncomputable def armChoicesCheck {α : Type} (choices : List α) (F : α → TranslatedArmDesign)
    (covers : ∀p,p∈choices → (F p).Covers)
    (lattice : ∀p,p∈choices → ArmCarrierLattice (F p)) (table : List (Nat×Nat)) : Bool :=
  choicesCheck choices (fun p hp => armRationalCarrier (F p) (covers p hp) (lattice p hp)) table

noncomputable def armChoicesEquiv {α : Type} (choices : List α) (F : α → TranslatedArmDesign)
    (covers : ∀p,p∈choices → (F p).Covers)
    (lattice : ∀p,p∈choices → ArmCarrierLattice (F p)) (table : List (Nat×Nat))
    (hc : armChoicesCheck choices F covers lattice table=true) (p : α) (hp : p∈choices) :
    Helper (armRationalCarrier (F p) (covers p hp) (lattice p hp)) ≃ Fin table.length :=
  armEquiv (F p) (covers p hp) (lattice p hp) table
    (choicesCheck_sound choices _ table hc p hp)

theorem mem_two_cases {α : Type} {p a b : α} (hp : p∈[a,b]) : p=a ∨ p=b := by
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using hp

theorem two_cases_mem {α : Type} {p a b : α} (hp : p=a ∨ p=b) : p∈[a,b] := by
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using hp

theorem mem_range_from_one {p n : Nat} (hp : p∈List.range' 1 n) : 1≤p ∧ p≤n := by
  rcases List.mem_range'.mp hp with ⟨k,hk,he⟩
  omega

theorem range_from_one_mem {p n : Nat} (ha : 1≤p) (hb : p≤n) : p∈List.range' 1 n := by
  apply List.mem_range'.mpr
  exact ⟨p-1,by omega,by omega⟩

#print axioms choicesCheck_sound
#print axioms choicesEquiv
#print axioms armChoicesEquiv
end CatalanCore.Uniform.Decay.Machine.Direct.Helpers
