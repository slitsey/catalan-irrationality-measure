module
public import CatalanCore.Uniform.Root.G239.Curve.RankExpressionsData
public import CatalanMeasure.CellCert.RawInts
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RankAnchors
open RankExpression CatalanCore.Uniform.Decay.Machine.Eval
def scale : ℕ := (((raw_ints% [0x100000000000000000033]).head!)).toNat
def input0 : Fin 5 → FBall := ![⟨((raw_ints% [-0x3095aaa0f67056460332b]).head!),((raw_ints% [0x0]).head!),(((raw_ints% [0x15798ee2308c3a]).head!)).toNat⟩,⟨((raw_ints% [-0x3102f9569d2b00649c3ae]).head!),((raw_ints% [0x0]).head!),(((raw_ints% [0x6b5fca6af2bd22]).head!)).toNat⟩,⟨((raw_ints% [0x1ee0bf00a1085fb88e73c]).head!),((raw_ints% [0x0]).head!),(((raw_ints% [0x6b5fca6af2bd22]).head!)).toNat⟩,⟨((raw_ints% [0x19bbe2999498190b20338]).head!),((raw_ints% [0x0]).head!),(((raw_ints% [0x6b5fca6af2bd22]).head!)).toNat⟩,⟨((raw_ints% [-0x51ca36f8237e35c907ecd]).head!),((raw_ints% [0x0]).head!),(((raw_ints% [0x10c6f7ffffef390a]).head!)).toNat⟩]
def coefficient0 : Fin 4 → FBall := ![⟨((raw_ints% [-0x8c4c1414273a3a92e5ee]).head!),((raw_ints% [0x0]).head!),(((raw_ints% [0x1e00b2fdce97e4b]).head!)).toNat⟩,⟨((raw_ints% [0x1894cbf93fa039cfce74]).head!),((raw_ints% [0x0]).head!),(((raw_ints% [0x2730143083e412d]).head!)).toNat⟩,⟨((raw_ints% [-0x17a29bea94689334c5d]).head!),((raw_ints% [0x0]).head!),(((raw_ints% [0x3156792d864fd1]).head!)).toNat⟩,⟨((raw_ints% [0x74863c76bdfddd138]).head!),((raw_ints% [0x0]).head!),(((raw_ints% [0xc7ced7dd2b44]).head!)).toNat⟩]
def sturm0 : Fin 4 → FBall := ![coefficient0 0,coefficient0 1,⟨((raw_ints% [0x1abb5dddc614304e]).head!),((raw_ints% [0x0]).head!),(((raw_ints% [0x1c0c70cca7083b5]).head!)).toNat⟩,⟨((raw_ints% [-0x13d80bf114ba86d]).head!),((raw_ints% [0x0]).head!),(((raw_ints% [0xd26f9361fe295]).head!)).toNat⟩]
def rankQ0 : FBall := ⟨((raw_ints% [0x17560419aa]).head!),((raw_ints% [0x0]).head!),(((raw_ints% [0x100e46ef43]).head!)).toNat⟩
def rankS0 : FBall := ⟨((raw_ints% [0x10301c5d2e3]).head!),((raw_ints% [0x0]).head!),(((raw_ints% [0x3234945b76]).head!)).toNat⟩
end CatalanCore.Uniform.Root.G239.Curve.RankAnchors
