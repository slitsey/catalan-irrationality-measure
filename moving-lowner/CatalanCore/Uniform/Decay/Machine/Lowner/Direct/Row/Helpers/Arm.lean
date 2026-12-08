module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Helpers.Table
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Types
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Helpers
open Lowner
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR

noncomputable def armCount (F : TranslatedArmDesign) (hc : F.Covers) (hl : ArmCarrierLattice F)
    (table : List (Nat×Nat)) : Nat := count (armRationalCarrier F hc hl) table

noncomputable def armIndex (F : TranslatedArmDesign) (hc : F.Covers) (hl : ArmCarrierLattice F)
    (table : List (Nat×Nat)) :
    Helper (armRationalCarrier F hc hl) ≃ Fin (armCount F hc hl table) :=
  index (armRationalCarrier F hc hl) (fun j => (Rows.descriptor_pole F hc hl j).2.2.2.2) table

/-- Fixed-length form: the finite receipt can be proved by cases on the
arithmetic parameter, without making the data's result type conditional. -/
noncomputable def armEquiv (F : TranslatedArmDesign) (hc : F.Covers) (hl : ArmCarrierLattice F)
    (table : List (Nat×Nat)) (hcheck : tableCheck (armRationalCarrier F hc hl) table=true) :
    Helper (armRationalCarrier F hc hl) ≃ Fin table.length :=
  equiv (armRationalCarrier F hc hl) (fun j => (Rows.descriptor_pole F hc hl j).2.2.2.2) table hcheck

theorem equiv_symm_key (D : ClassDRationalDesign) (hexact : ∀ j,(D.pole j).headError=0)
    (table : List (Nat×Nat)) (hc : tableCheck D table=true) (i : Fin table.length) :
    key ((equiv D hexact table hc).symm i)=table.get i := helperAt_key D table hc i

def allTablesCheck {k : Nat} (designs : Fin k → ClassDRationalDesign)
    (tables : Fin k → List (Nat×Nat)) : Bool :=
  (List.finRange k).all (fun i => tableCheck (designs i) (tables i))

theorem allTablesCheck_sound {k : Nat} (designs : Fin k → ClassDRationalDesign)
    (tables : Fin k → List (Nat×Nat)) (hc : allTablesCheck designs tables=true) (i : Fin k) :
    tableCheck (designs i) (tables i)=true :=
  List.all_eq_true.mp hc i (List.mem_finRange i)

noncomputable def familyEquiv {k : Nat} (designs : Fin k → ClassDRationalDesign)
    (hexact : ∀i j,((designs i).pole j).headError=0) (tables : Fin k → List (Nat×Nat))
    (hc : allTablesCheck designs tables=true) (i : Fin k) :
    Helper (designs i) ≃ Fin (tables i).length :=
  equiv (designs i) (hexact i) (tables i) (allTablesCheck_sound designs tables hc i)

#print axioms armIndex
#print axioms armEquiv
#print axioms equiv_symm_key
#print axioms allTablesCheck_sound
#print axioms familyEquiv
end CatalanCore.Uniform.Decay.Machine.Direct.Helpers
