module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row1.Data
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row1
open SolveAux CoverAux Band Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable def endpoint {D : ClassDRationalDesign} (index : Helper D ≃ Fin 3) : EndpointCode D leaves (.param 2) where
  pointCount := 7
  gapCount := 5
  bandCount := 0
  headCount := 3
  helperIndex := index
  points := ![⟨.param 2,.param 2,none,some 7,0,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.const (-12/91),.const (-12/91),none,none,1,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.const (-13/180),.const (-13/180),none,none,2,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.const 0,.const 0,none,none,3,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.const 1,.const 1,none,none,4,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.const (107/80),.const (107/80),none,none,5,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩,⟨.param 3,.param 2,none,none,0,by intro i hi; cases hi <;> rfl,by intro i hi; cases hi <;> rfl,rfl⟩]
  junction := 0
  junction_point := rfl
  bankCut := .add (.param 2) (.const (-1))
  left := ![false,false,false,false,false,false,false]
  bankLeft := ![false,false,false,false,false,false,false]
  gapLo := ![6,1,2,3,4]
  gapHi := ![1,2,3,4,5]
  gapWeight := ![.const 3,.const 2,.const 1,.const 1,.const (1/2)]
  bandLo := Fin.elim0
  bandHi := Fin.elim0
  bandBase := Fin.elim0
  heads := ![3,1,2]
  bandRe_present := fun i => Fin.elim0 i
  bandLoIm_present := fun i => Fin.elim0 i
  bandHiIm_present := fun i => Fin.elim0 i
def rateExpression : Expr n (leaves.length+1) := .add (.add (.add (.mul (.const (-2)) (.integral ((0:Fin leaves.length).castSucc))) (.add (.mul (.const (3)) (.add (.integral ((1:Fin leaves.length).castSucc)) (.neg (.integral ((0:Fin leaves.length).castSucc))))) (.add (.mul (.const (2)) (.add (.integral ((2:Fin leaves.length).castSucc)) (.neg (.integral ((1:Fin leaves.length).castSucc))))) (.add (.mul (.const (1)) (.add (.integral ((3:Fin leaves.length).castSucc)) (.neg (.integral ((2:Fin leaves.length).castSucc))))) (.add (.mul (.const (1)) (.add (.integral ((4:Fin leaves.length).castSucc)) (.neg (.integral ((3:Fin leaves.length).castSucc))))) (.add (.mul (.const ((1/2))) (.add (.integral ((5:Fin leaves.length).castSucc)) (.neg (.integral ((4:Fin leaves.length).castSucc))))) (.const (0)))))))) (.const (0))) (.neg (.add (.mul (.const (2)) (.add (.integral ((3:Fin leaves.length).castSucc)) (.neg (.integral ((0:Fin leaves.length).castSucc))))) (.add (.mul (.const (2)) (.add (.integral ((1:Fin leaves.length).castSucc)) (.neg (.integral ((0:Fin leaves.length).castSucc))))) (.add (.mul (.const (2)) (.add (.integral ((2:Fin leaves.length).castSucc)) (.neg (.integral ((0:Fin leaves.length).castSucc))))) (.const (0))))))
def rateClassification : List (Guard n (leaves.length+1)) := [⟨.const (0),.nonnegative⟩,⟨.add (.param 2) (.neg (.add (.param 2) (.const (-1)))),.nonnegative⟩,⟨.add (.const (-12/91)) (.neg (.param 2)),.nonnegative⟩,⟨.add (.const (-12/91)) (.neg (.add (.param 2) (.const (-1)))),.nonnegative⟩,⟨.add (.const (-13/180)) (.neg (.param 2)),.nonnegative⟩,⟨.add (.const (-13/180)) (.neg (.add (.param 2) (.const (-1)))),.nonnegative⟩,⟨.add (.const 0) (.neg (.param 2)),.nonnegative⟩,⟨.add (.const 0) (.neg (.add (.param 2) (.const (-1)))),.nonnegative⟩,⟨.add (.const 1) (.neg (.param 2)),.nonnegative⟩,⟨.add (.const 1) (.neg (.add (.param 2) (.const (-1)))),.nonnegative⟩,⟨.add (.const (107/80)) (.neg (.param 2)),.nonnegative⟩,⟨.add (.const (107/80)) (.neg (.add (.param 2) (.const (-1)))),.nonnegative⟩,⟨.add (.param 3) (.neg (.param 2)),.nonnegative⟩,⟨.add (.param 3) (.neg (.add (.param 2) (.const (-1)))),.nonnegative⟩]
def arithmeticCheck : Bool := piInterval.strictPositive && checkAll (rateClassification++[⟨.add rateExpression (.neg (.const ((187/160)*loss+rate))),.nonnegative⟩]) boxLo boxHi (valuesWithPi valueIntervals (piInverse piInterval))
theorem arithmetic_check : arithmeticCheck=true := by decide +kernel
theorem expression_eq {D : ClassDRationalDesign} (index : Helper D ≃ Fin 3) : (endpoint index).expression=rateExpression := by rfl
theorem classification_eq {D : ClassDRationalDesign} (index : Helper D ≃ Fin 3) : (endpoint index).classificationGuards=rateClassification := by rfl
theorem rate_check {D : ClassDRationalDesign} (index : Helper D ≃ Fin 3)
    (hMass : D.blocks.totalMass=(187/160)) :
    (endpoint index).check rate loss boxLo boxHi valueIntervals piInterval=true := by
  simp only [EndpointCode.check,EndpointCode.guards,EndpointCode.rateGuard,hMass,expression_eq,classification_eq]
  exact arithmetic_check
#print axioms arithmetic_check
#print axioms rate_check
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row1
