module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Check
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.PackedV
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct

structure RootGuess where
  label : String
  centre : ℚ×ℚ
structure SignPointData where
  t : ℚ
  radicalCentre : ℚ×ℚ
  radicalRadius : ℚ
  rootGuesses : List RootGuess
structure PieceCertificate where
  a : ℚ
  h : ℚ
  v : PackedV
  delta : ℚ
  positive : Bool
  signPoint : SignPointData
  target : ℚ×ℚ
structure IntegralCertificate where
  quantity : String
  component : String
  parameterLo : List ℚ
  parameterHi : List ℚ
  pieces : List PieceCertificate
  target : ℚ×ℚ
  sourceHash : String

end CatalanCore.Uniform.Decay.Machine.Direct
