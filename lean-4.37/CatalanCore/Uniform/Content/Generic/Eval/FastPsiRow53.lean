module

public import CatalanCore.Uniform.Content.Generic.Eval.FastPsiTicks
public import CatalanMeasure.CellCert.RawInts

/-! # The ψ Taylor row at p = 53, d = 24, checked once

`fastPsiRow53` is the digamma row `(jetPsiRows 53 24).psi` as flat ticks `lo, hi, …` (odd scale
2^63 + 1; 0 of its 48 entries is divisible by 2^64).  `fastPsiRow53_ok` is the only kernel check
of the row; every chunk of atoms then reads `fastRows fastPsiRow53`.  Loss at this precision is
about 2 * (total |psi coefficient| mass) / 2^53 (2.4e-12 for the G239 expression).
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace CatalanCore.Uniform.Content.Generic.Eval

def fastPsiRow53 : List ℤ := raw_ints% [3047012489772996484, 3047012489772996486, 499003112093349312, 499003112093349313, 108076166668063663, 108076166668063665, 26131350019515714, 26131350019515717, 6690724661897815, 6690724661897820, 1772400417012689, 1772400417012698, 479875123879216, 479875123879233, 131850448425805, 131850448425838, 36600572931744, 36600572931809, 10234702380169, 10234702380299, 2877241964267, 2877241964381, 812051794481, 812051794486, 229859523429, 229859523431, 65207352690, 65207352708, 18529047627, 18529047629, 5271799106, 5271799107, 1501356694, 1501356736, 427887971, 427887976, 122017732, 122017734, 34810135, 34810137, 9934246, 9934247, 2835810, 2835823, 809668, 809671, 231208, 231210]

theorem fastPsiRow53_ok : ivFlat (jetPsiRows 53 24).psi = fastPsiRow53 := by
  decide +kernel

theorem fastRows53_eq : fastRows fastPsiRow53 = jetPsiRows 53 24 :=
  fastRows_eq 53 24 _ fastPsiRow53_ok

#print axioms fastRows53_eq
end CatalanCore.Uniform.Content.Generic.Eval
