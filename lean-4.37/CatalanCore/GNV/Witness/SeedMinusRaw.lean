module
public meta import Lean.Elab.Term
/-!
# Raw natural-number list literals (seed minus certificate data)

`raw_nats% [3, 5, 7]` elaborates directly to `List.cons 3 (List.cons 5 …)` with raw `Nat` literals:
no `OfNat` instance synthesis per element.  It is definitionally the same list.
-/

declare_syntax_cat rawnat
syntax num : rawnat
syntax (name := rawNatsStx) "raw_nats% " "[" rawnat,* "]" : term

public meta section
namespace CatalanCore.GNV.Witness.SeedMinus
open Lean Elab Term

@[term_elab rawNatsStx] def elabRawNats : TermElab := fun stx _ => do
  let nat := Lean.mkConst ``Nat
  let mut acc := mkApp (Lean.mkConst ``List.nil [Level.zero]) nat
  for a in stx[2].getSepArgs.reverse do
    let z : Nat ← match a with
      | `(rawnat| $n:num) => pure n.getNat
      | _ => throwUnsupportedSyntax
    acc := mkApp3 (Lean.mkConst ``List.cons [Level.zero]) nat (mkRawNatLit z) acc
  return acc

end CatalanCore.GNV.Witness.SeedMinus
end
