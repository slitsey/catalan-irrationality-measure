module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row16.Data
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row16
open SolveAux CoverAux Band Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable def endpoint {D : ClassDRationalDesign} (index : Helper D ≃ Fin 2) : EndpointCode D leaves (.param 1) where
  pointCount := 7
  gapCount := 5
  bandCount := 1
  headCount := 2
  helperIndex := index
  points := ![⟨.param 1,.param 1,none,some 10,0,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.const (-23653/158710),.const (-23653/158710),none,none,1,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.const 0,.const 0,none,none,2,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.param 2,.param 2,some 7,some 8,3,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.const 1,.const 1,none,none,4,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.param 3,.param 3,none,some 9,5,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.const (1663/1345),.const (1663/1345),none,none,6,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩]
  junction := 0
  junction_point := rfl
  bankCut := .add (.param 1) (.const (-1))
  left := ![false,false,false,false,false,false,false]
  bankLeft := ![false,false,false,false,false,false,false]
  gapLo := ![0,1,2,5,4]
  gapHi := ![1,2,3,4,6]
  gapWeight := ![.const 2,.const 1,.const 1,.const 1,.const (1/2)]
  bandLo := ![3]
  bandHi := ![5]
  bandBase := ![.const 3]
  heads := ![2,1]
  bandRe_present := by intro i; fin_cases i <;> rfl
  bandLoIm_present := by intro i; fin_cases i <;> rfl
  bandHiIm_present := by intro i; fin_cases i <;> rfl
def rateExpression : Expr n (leaves.length+1) := .add (.add (.add (.mul (.const (-2)) (.integral ((0:Fin leaves.length).castSucc))) (.add (.mul (.const (2)) (.add (.integral ((1:Fin leaves.length).castSucc)) (.neg (.integral ((0:Fin leaves.length).castSucc))))) (.add (.mul (.const (1)) (.add (.integral ((2:Fin leaves.length).castSucc)) (.neg (.integral ((1:Fin leaves.length).castSucc))))) (.add (.mul (.const (1)) (.add (.integral ((3:Fin leaves.length).castSucc)) (.neg (.integral ((2:Fin leaves.length).castSucc))))) (.add (.mul (.const (1)) (.add (.integral ((4:Fin leaves.length).castSucc)) (.neg (.integral ((5:Fin leaves.length).castSucc))))) (.add (.mul (.const ((1/2))) (.add (.integral ((6:Fin leaves.length).castSucc)) (.neg (.integral ((4:Fin leaves.length).castSucc))))) (.const (0)))))))) (.add (.add (.mul (.const (3)) (.add (.integral ((5:Fin leaves.length).castSucc)) (.neg (.integral ((3:Fin leaves.length).castSucc))))) (.neg (.mul (.integral ((7:Fin leaves.length).castSucc)) (.add (.mul (.integral ((9:Fin leaves.length).castSucc)) (.integral (Fin.last leaves.length))) (.neg (.mul (.integral ((8:Fin leaves.length).castSucc)) (.integral (Fin.last leaves.length)))))))) (.const (0)))) (.neg (.add (.mul (.const (2)) (.add (.integral ((2:Fin leaves.length).castSucc)) (.neg (.integral ((0:Fin leaves.length).castSucc))))) (.add (.mul (.const (2)) (.add (.integral ((1:Fin leaves.length).castSucc)) (.neg (.integral ((0:Fin leaves.length).castSucc))))) (.const (0)))))
def rateClassification : List (Guard n (leaves.length+1)) := [⟨.const (0),.nonnegative⟩,⟨.add (.param 1) (.neg (.add (.param 1) (.const (-1)))),.nonnegative⟩,⟨.add (.const (-23653/158710)) (.neg (.param 1)),.nonnegative⟩,⟨.add (.const (-23653/158710)) (.neg (.add (.param 1) (.const (-1)))),.nonnegative⟩,⟨.add (.const 0) (.neg (.param 1)),.nonnegative⟩,⟨.add (.const 0) (.neg (.add (.param 1) (.const (-1)))),.nonnegative⟩,⟨.add (.param 2) (.neg (.param 1)),.nonnegative⟩,⟨.add (.param 2) (.neg (.add (.param 1) (.const (-1)))),.nonnegative⟩,⟨.add (.const 1) (.neg (.param 1)),.nonnegative⟩,⟨.add (.const 1) (.neg (.add (.param 1) (.const (-1)))),.nonnegative⟩,⟨.add (.param 3) (.neg (.param 1)),.nonnegative⟩,⟨.add (.param 3) (.neg (.add (.param 1) (.const (-1)))),.nonnegative⟩,⟨.add (.const (1663/1345)) (.neg (.param 1)),.nonnegative⟩,⟨.add (.const (1663/1345)) (.neg (.add (.param 1) (.const (-1)))),.nonnegative⟩]
def arithmeticCheck : Bool := piInterval.strictPositive && checkAll (rateClassification++[⟨.add rateExpression (.neg (.const ((1504/1345)*loss+rate))),.nonnegative⟩]) boxLo boxHi (valuesWithPi valueIntervals (piInverse piInterval))
theorem arithmetic_check : arithmeticCheck=true := by decide +kernel
theorem expression_eq {D : ClassDRationalDesign} (index : Helper D ≃ Fin 2) : (endpoint index).expression=rateExpression := by rfl
theorem classification_eq {D : ClassDRationalDesign} (index : Helper D ≃ Fin 2) : (endpoint index).classificationGuards=rateClassification := by rfl
theorem rate_check {D : ClassDRationalDesign} (index : Helper D ≃ Fin 2)
    (hMass : D.blocks.totalMass=(1504/1345)) :
    (endpoint index).check rate loss boxLo boxHi valueIntervals piInterval=true := by
  simp only [EndpointCode.check,EndpointCode.guards,EndpointCode.rateGuard,hMass,expression_eq,classification_eq]
  exact arithmetic_check
#print axioms arithmetic_check
#print axioms rate_check
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row16
