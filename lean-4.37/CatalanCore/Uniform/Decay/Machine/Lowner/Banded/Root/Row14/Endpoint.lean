module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row14.Data
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row14
open SolveAux CoverAux Band Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable def endpoint {D : ClassDRationalDesign} (index : Helper D ≃ Fin 3) : EndpointCode D leaves (.param 2) where
  pointCount := 9
  gapCount := 6
  bandCount := 1
  headCount := 3
  helperIndex := index
  points := ![⟨.param 2,.param 2,none,some 11,0,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.const (-4/27),.const (-4/27),none,none,1,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.const (-7/211),.const (-7/211),none,none,2,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.const 0,.const 0,none,none,3,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.param 4,.param 4,some 8,some 9,4,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.const 1,.const 1,none,none,5,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.param 5,.param 5,none,some 10,6,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.const (241/213),.const (241/213),none,none,7,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.param 3,.param 2,none,none,0,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩]
  junction := 0
  junction_point := rfl
  bankCut := .add (.param 2) (.const (-1))
  left := ![false,true,false,false,false,false,false,false,false]
  bankLeft := ![false,false,false,false,false,false,false,false,false]
  gapLo := ![1,8,2,3,6,5]
  gapHi := ![0,2,3,4,5,7]
  gapWeight := ![.const 1,.const 2,.const 1,.const 1,.const 1,.const (1/2)]
  bandLo := ![4]
  bandHi := ![6]
  bandBase := ![.const 3]
  heads := ![3,2,1]
  bandRe_present := by intro i; fin_cases i <;> rfl
  bandLoIm_present := by intro i; fin_cases i <;> rfl
  bandHiIm_present := by intro i; fin_cases i <;> rfl
def rateExpression : Expr n (leaves.length+1) := .add (.add (.add (.mul (.const (-2)) (.integral ((0:Fin leaves.length).castSucc))) (.add (.mul (.const (1)) (.add (.integral ((0:Fin leaves.length).castSucc)) (.neg (.add (.neg (.integral ((1:Fin leaves.length).castSucc))) (.mul (.const (2)) (.integral ((0:Fin leaves.length).castSucc))))))) (.add (.mul (.const (2)) (.add (.integral ((2:Fin leaves.length).castSucc)) (.neg (.integral ((0:Fin leaves.length).castSucc))))) (.add (.mul (.const (1)) (.add (.integral ((3:Fin leaves.length).castSucc)) (.neg (.integral ((2:Fin leaves.length).castSucc))))) (.add (.mul (.const (1)) (.add (.integral ((4:Fin leaves.length).castSucc)) (.neg (.integral ((3:Fin leaves.length).castSucc))))) (.add (.mul (.const (1)) (.add (.integral ((5:Fin leaves.length).castSucc)) (.neg (.integral ((6:Fin leaves.length).castSucc))))) (.add (.mul (.const ((1/2))) (.add (.integral ((7:Fin leaves.length).castSucc)) (.neg (.integral ((5:Fin leaves.length).castSucc))))) (.const (0))))))))) (.add (.add (.mul (.const (3)) (.add (.integral ((6:Fin leaves.length).castSucc)) (.neg (.integral ((4:Fin leaves.length).castSucc))))) (.neg (.mul (.integral ((8:Fin leaves.length).castSucc)) (.add (.mul (.integral ((10:Fin leaves.length).castSucc)) (.integral (Fin.last leaves.length))) (.neg (.mul (.integral ((9:Fin leaves.length).castSucc)) (.integral (Fin.last leaves.length)))))))) (.const (0)))) (.neg (.add (.mul (.const (2)) (.add (.integral ((3:Fin leaves.length).castSucc)) (.neg (.integral ((0:Fin leaves.length).castSucc))))) (.add (.mul (.const (2)) (.add (.integral ((2:Fin leaves.length).castSucc)) (.neg (.integral ((0:Fin leaves.length).castSucc))))) (.add (.mul (.const (2)) (.add (.integral ((1:Fin leaves.length).castSucc)) (.neg (.integral ((0:Fin leaves.length).castSucc))))) (.const (0))))))
def rateClassification : List (Guard n (leaves.length+1)) := [⟨.const (0),.nonnegative⟩,⟨.add (.param 2) (.neg (.add (.param 2) (.const (-1)))),.nonnegative⟩,⟨.add (.param 2) (.neg (.const (-4/27))),.positive⟩,⟨.add (.const (-4/27)) (.neg (.add (.param 2) (.const (-1)))),.nonnegative⟩,⟨.add (.const (-7/211)) (.neg (.param 2)),.nonnegative⟩,⟨.add (.const (-7/211)) (.neg (.add (.param 2) (.const (-1)))),.nonnegative⟩,⟨.add (.const 0) (.neg (.param 2)),.nonnegative⟩,⟨.add (.const 0) (.neg (.add (.param 2) (.const (-1)))),.nonnegative⟩,⟨.add (.param 4) (.neg (.param 2)),.nonnegative⟩,⟨.add (.param 4) (.neg (.add (.param 2) (.const (-1)))),.nonnegative⟩,⟨.add (.const 1) (.neg (.param 2)),.nonnegative⟩,⟨.add (.const 1) (.neg (.add (.param 2) (.const (-1)))),.nonnegative⟩,⟨.add (.param 5) (.neg (.param 2)),.nonnegative⟩,⟨.add (.param 5) (.neg (.add (.param 2) (.const (-1)))),.nonnegative⟩,⟨.add (.const (241/213)) (.neg (.param 2)),.nonnegative⟩,⟨.add (.const (241/213)) (.neg (.add (.param 2) (.const (-1)))),.nonnegative⟩,⟨.add (.param 3) (.neg (.param 2)),.nonnegative⟩,⟨.add (.param 3) (.neg (.add (.param 2) (.const (-1)))),.nonnegative⟩]
def arithmeticCheck : Bool := piInterval.strictPositive && checkAll (rateClassification++[⟨.add rateExpression (.neg (.const ((227/213)*loss+rate))),.nonnegative⟩]) boxLo boxHi (valuesWithPi valueIntervals (piInverse piInterval))
theorem arithmetic_check : arithmeticCheck=true := by decide +kernel
theorem expression_eq {D : ClassDRationalDesign} (index : Helper D ≃ Fin 3) : (endpoint index).expression=rateExpression := by rfl
theorem classification_eq {D : ClassDRationalDesign} (index : Helper D ≃ Fin 3) : (endpoint index).classificationGuards=rateClassification := by rfl
theorem rate_check {D : ClassDRationalDesign} (index : Helper D ≃ Fin 3)
    (hMass : D.blocks.totalMass=(227/213)) :
    (endpoint index).check rate loss boxLo boxHi valueIntervals piInterval=true := by
  simp only [EndpointCode.check,EndpointCode.guards,EndpointCode.rateGuard,hMass,expression_eq,classification_eq]
  exact arithmetic_check
#print axioms arithmetic_check
#print axioms rate_check
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row14
