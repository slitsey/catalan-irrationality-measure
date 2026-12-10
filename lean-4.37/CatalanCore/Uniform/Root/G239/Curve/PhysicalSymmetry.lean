module

public import CatalanCore.Uniform.Root.G239.Curve.Coefficients

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.AlgebraicData

open CatalanMeasure.Parametric

theorem G_conj {P : Parameters} (d : AlgebraicData P) (y t : ℂ) :
    d.G (star y) (star t)=star (d.G y t) := by
  simp [G,GPolynomial,N2,N3,N4]

theorem G_real {P : Parameters} (d : AlgebraicData P) (y t : ℝ) :
    (d.G y t).im=0 := by
  have h : d.G y t=star (d.G y t) := by
    simpa using G_conj d (y : ℂ) (t : ℂ)
  have hi := congrArg Complex.im h
  simp at hi
  linarith

theorem G_hasDerivAt {P : Parameters} (d : AlgebraicData P) (y t : ℂ) :
    HasDerivAt (fun u => d.G u t) (d.Gy y t) y :=
  (d.GPolynomial t).hasDerivAt y

#print axioms G_conj
#print axioms G_real
#print axioms G_hasDerivAt

end CatalanCore.Uniform.Root.G239.Curve.AlgebraicData
