module
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
public import CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmDesign
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR Content.Generic.UR.GuardedDensity

deriving instance DecidableEq for ICoeff, Coeff, Affine, ReciprocalAffine, IExpr, Guard, GExpr
deriving instance DecidableEq for TranslatedArmMode

end CatalanCore.Uniform.ClassD
