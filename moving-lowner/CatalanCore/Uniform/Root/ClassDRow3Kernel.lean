module
public import CatalanCore.Uniform.Root.ClassDRow3
public import CatalanCore.Uniform.Content.Machine.OrderOneReduction
public import CatalanMeasure.CellCert.RawInts
import Mathlib.Data.List.Forall2
import all CatalanCore.Uniform.Content.Machine.OrderOneReduction
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

def classDRow3ThirdKernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-206139532017591]).headD 0) ((raw_ints% [63045218642560]).headD 0), [], [], [], []⟩

def classDRow3ThirdUnit1Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-558407]).headD 0) ((raw_ints% [2042934]).headD 0), [⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [15]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3Third_unit1_band0_kernel :
    sparseBandValue (translatedWindow (classDRow3Design (1/3))) (max 1 (translatedClosedStart ((classDRow3Design (1/3))).canonical))
      ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2).getD 0 []) = classDRow3ThirdUnit1Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2).getD 0 []) = classDRow3ThirdUnit1Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow3Third_unit1_band0_kernel

def classDRow3ThirdUnit1Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-122230916683]).headD 0) ((raw_ints% [37940672160]).headD 0), [⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [-33755]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [174]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [354]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [354]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-221]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [58]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [58]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [-221]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [116]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [116]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-376]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [174]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [590]).headD 0), Rat.divInt ((raw_ints% [-33755]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [590]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-45673]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [-45673]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [203]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [203]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [-221]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [203]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [203]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [290]).headD 0), Rat.divInt ((raw_ints% [-45673]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [290]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [71862]).headD 0), Rat.divInt ((raw_ints% [-45673]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [71862]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [354]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [354]).headD 0), Rat.divInt ((raw_ints% [45]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [45]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [348]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [41064]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [826]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [41064]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [826]).headD 0), Rat.divInt ((raw_ints% [2131]).headD 0) ((raw_ints% [6844]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [2131]).headD 0) ((raw_ints% [6844]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [41064]).headD 0), Rat.divInt ((raw_ints% [-23489]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [145]).headD 0), Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [71862]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [71862]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-66205]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [41064]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [145]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-10]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [377]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [377]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [174]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [174]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [472]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [472]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [348]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [435]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1062]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3Third_unit1_band1_kernel :
    sparseBandValue (translatedWindow (classDRow3Design (1/3))) (max 1 (translatedClosedStart ((classDRow3Design (1/3))).canonical))
      ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2).getD 1 []) = classDRow3ThirdUnit1Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2).getD 1 []) = classDRow3ThirdUnit1Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow3Third_unit1_band1_kernel

def classDRow3ThirdUnit1Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-13638631129309]).headD 0) ((raw_ints% [55507203370080]).headD 0), [⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1062]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [61596]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [61596]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [61596]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [61596]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [435]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [435]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [464]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [464]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [112926]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [112926]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [590]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [590]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [13]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [13]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [435]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [522]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [551]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [551]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [551]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [551]).headD 0), Rat.divInt ((raw_ints% [1889]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1889]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [16]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [16]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [708]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [708]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [133458]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [133458]).headD 0), Rat.divInt ((raw_ints% [45]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [45]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1298]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1298]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [522]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [609]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [82128]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [82128]).headD 0), Rat.divInt ((raw_ints% [19]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [19]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [153990]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [153990]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1534]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1534]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [609]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [319]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [609]).headD 0), Rat.divInt ((raw_ints% [-65]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [696]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [319]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [609]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [19]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [19]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [638]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [638]).headD 0), Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [174522]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [174522]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [696]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [725]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [348]).headD 0), Rat.divInt ((raw_ints% [-65]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [783]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [725]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-22]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [348]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [22]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [22]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [725]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [725]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [944]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [944]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1770]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1770]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [15]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [102660]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-22]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [102660]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [195054]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-22]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [195054]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [783]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-22]).headD 0) ((raw_ints% [3]).headD 0)⟩]⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3Third_unit1_band2_kernel :
    sparseBandValue (translatedWindow (classDRow3Design (1/3))) (max 1 (translatedClosedStart ((classDRow3Design (1/3))).canonical))
      ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2).getD 2 []) = classDRow3ThirdUnit1Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2).getD 2 []) = classDRow3ThirdUnit1Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow3Third_unit1_band2_kernel

def classDRow3ThirdUnit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1282159947149]).headD 0) ((raw_ints% [342637057840]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3Third_unit1_kernel :
    (orderOneSortedExpression (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1).integrateSparse
      (translatedWindow (classDRow3Design (1/3)))=some classDRow3ThirdUnit1KernelValue := by
  have hBands : List.Forall₂ (fun part value => sparseBandValue (translatedWindow (classDRow3Design (1/3))) (max 1 (translatedClosedStart ((classDRow3Design (1/3))).canonical)) part=value)
      (orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2) [classDRow3ThirdUnit1Band0KernelValue, classDRow3ThirdUnit1Band1KernelValue, classDRow3ThirdUnit1Band2KernelValue] := by
    apply List.forall₂_of_length_eq_of_get (by decide +kernel)
    intro i hi hj
    have hlt : i<3 := hj
    interval_cases i
    · change sparseBandValue (translatedWindow (classDRow3Design (1/3))) (max 1 (translatedClosedStart ((classDRow3Design (1/3))).canonical)) ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2)[0]) = classDRow3ThirdUnit1Band0KernelValue
      rw [List.getElem_eq_getD []]
      exact classDRow3Third_unit1_band0_kernel
    · change sparseBandValue (translatedWindow (classDRow3Design (1/3))) (max 1 (translatedClosedStart ((classDRow3Design (1/3))).canonical)) ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2)[1]) = classDRow3ThirdUnit1Band1KernelValue
      rw [List.getElem_eq_getD []]
      exact classDRow3Third_unit1_band1_kernel
    · change sparseBandValue (translatedWindow (classDRow3Design (1/3))) (max 1 (translatedClosedStart ((classDRow3Design (1/3))).canonical)) ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2)[2]) = classDRow3ThirdUnit1Band2KernelValue
      rw [List.getElem_eq_getD []]
      exact classDRow3Third_unit1_band2_kernel
  exact GExpr.integrateSparse_of_bandValues
    (orderOneSortedExpression (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1) (translatedWindow (classDRow3Design (1/3))) (max 1 (translatedClosedStart ((classDRow3Design (1/3))).canonical))
    (orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2) [classDRow3ThirdUnit1Band0KernelValue, classDRow3ThirdUnit1Band1KernelValue, classDRow3ThirdUnit1Band2KernelValue] (orderOneBand_packet (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2) hBands
    classDRow3ThirdUnit1KernelValue (by decide +kernel)

#print axioms classDRow3Third_unit1_kernel

def classDRow3ThirdUnit5Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-558407]).headD 0) ((raw_ints% [2042934]).headD 0), [⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [15]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3Third_unit5_band0_kernel :
    sparseBandValue (translatedWindow (classDRow3Design (1/3))) (max 1 (translatedClosedStart ((classDRow3Design (1/3))).canonical))
      ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2).getD 0 []) = classDRow3ThirdUnit5Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2).getD 0 []) = classDRow3ThirdUnit5Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow3Third_unit5_band0_kernel

def classDRow3ThirdUnit5Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-1120488845873]).headD 0) ((raw_ints% [486905292720]).headD 0), [⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-17530]).headD 0) ((raw_ints% [5133]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-251]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [58]).headD 0), Rat.divInt ((raw_ints% [-133]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [58]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-23489]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-25141]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-35407]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-23489]).headD 0) ((raw_ints% [5133]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [174]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [2131]).headD 0) ((raw_ints% [3422]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [2131]).headD 0) ((raw_ints% [3422]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [-23489]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [145]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [145]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [145]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [145]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [354]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [-66205]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [354]).headD 0), Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [-221]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-45673]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [174]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [116]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [116]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [590]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [590]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [-43063]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [232]).headD 0), Rat.divInt ((raw_ints% [-43063]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [-66205]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [232]).headD 0), Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [-221]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [71862]).headD 0), Rat.divInt ((raw_ints% [-45673]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [71862]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [354]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [354]).headD 0), Rat.divInt ((raw_ints% [45]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [45]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [319]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [41064]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [41064]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [826]).headD 0), Rat.divInt ((raw_ints% [-33755]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [348]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [319]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [826]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [319]).headD 0), Rat.divInt ((raw_ints% [-45673]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [319]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [41064]).headD 0), Rat.divInt ((raw_ints% [-45673]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [71862]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-66205]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [41064]).headD 0), Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [71862]).headD 0), Rat.divInt ((raw_ints% [-221]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [174]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [174]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [11]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [11]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [472]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [472]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [348]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [435]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1062]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1062]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [406]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3Third_unit5_band1_kernel :
    sparseBandValue (translatedWindow (classDRow3Design (1/3))) (max 1 (translatedClosedStart ((classDRow3Design (1/3))).canonical))
      ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2).getD 1 []) = classDRow3ThirdUnit5Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2).getD 1 []) = classDRow3ThirdUnit5Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow3Third_unit5_band1_kernel

def classDRow3ThirdUnit5Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-901786277893]).headD 0) ((raw_ints% [4072298811840]).headD 0), [⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [406]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [493]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [493]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [14]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [14]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [61596]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [61596]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [112926]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [112926]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [590]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [590]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [435]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [522]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [580]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [580]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [17]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [17]).headD 0), Rat.divInt ((raw_ints% [1889]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1889]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [708]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [708]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [133458]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [133458]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1298]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1298]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [522]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [609]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [82128]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [82128]).headD 0), Rat.divInt ((raw_ints% [19]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [19]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [153990]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [153990]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1534]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1534]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [609]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [696]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [20]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [82128]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [667]).headD 0), Rat.divInt ((raw_ints% [-65]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [20]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [82128]).headD 0), Rat.divInt ((raw_ints% [-10613]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [667]).headD 0), Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-65]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [26]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [174522]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [174522]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [696]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [783]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [23]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [23]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [754]).headD 0), Rat.divInt ((raw_ints% [-10613]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [944]).headD 0), Rat.divInt ((raw_ints% [-65]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [754]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [-10613]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [944]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [667]).headD 0), Rat.divInt ((raw_ints% [-65]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [667]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1770]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [26]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1770]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [26]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [15]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [102660]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [29]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [102660]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [195054]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [195054]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [783]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [3]).headD 0)⟩]⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3Third_unit5_band2_kernel :
    sparseBandValue (translatedWindow (classDRow3Design (1/3))) (max 1 (translatedClosedStart ((classDRow3Design (1/3))).canonical))
      ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2).getD 2 []) = classDRow3ThirdUnit5Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2).getD 2 []) = classDRow3ThirdUnit5Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow3Third_unit5_band2_kernel

def classDRow3ThirdUnit5KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-663013660751]).headD 0) ((raw_ints% [237012100160]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3Third_unit5_kernel :
    (orderOneSortedExpression (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5).integrateSparse
      (translatedWindow (classDRow3Design (1/3)))=some classDRow3ThirdUnit5KernelValue := by
  have hBands : List.Forall₂ (fun part value => sparseBandValue (translatedWindow (classDRow3Design (1/3))) (max 1 (translatedClosedStart ((classDRow3Design (1/3))).canonical)) part=value)
      (orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2) [classDRow3ThirdUnit5Band0KernelValue, classDRow3ThirdUnit5Band1KernelValue, classDRow3ThirdUnit5Band2KernelValue] := by
    apply List.forall₂_of_length_eq_of_get (by decide +kernel)
    intro i hi hj
    have hlt : i<3 := hj
    interval_cases i
    · change sparseBandValue (translatedWindow (classDRow3Design (1/3))) (max 1 (translatedClosedStart ((classDRow3Design (1/3))).canonical)) ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2)[0]) = classDRow3ThirdUnit5Band0KernelValue
      rw [List.getElem_eq_getD []]
      exact classDRow3Third_unit5_band0_kernel
    · change sparseBandValue (translatedWindow (classDRow3Design (1/3))) (max 1 (translatedClosedStart ((classDRow3Design (1/3))).canonical)) ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2)[1]) = classDRow3ThirdUnit5Band1KernelValue
      rw [List.getElem_eq_getD []]
      exact classDRow3Third_unit5_band1_kernel
    · change sparseBandValue (translatedWindow (classDRow3Design (1/3))) (max 1 (translatedClosedStart ((classDRow3Design (1/3))).canonical)) ((orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2)[2]) = classDRow3ThirdUnit5Band2KernelValue
      rw [List.getElem_eq_getD []]
      exact classDRow3Third_unit5_band2_kernel
  exact GExpr.integrateSparse_of_bandValues
    (orderOneSortedExpression (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5) (translatedWindow (classDRow3Design (1/3))) (max 1 (translatedClosedStart ((classDRow3Design (1/3))).canonical))
    (orderOneBandParts (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2) [classDRow3ThirdUnit5Band0KernelValue, classDRow3ThirdUnit5Band1KernelValue, classDRow3ThirdUnit5Band2KernelValue] (orderOneBand_packet (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2) hBands
    classDRow3ThirdUnit5KernelValue (by decide +kernel)

#print axioms classDRow3Third_unit5_kernel

theorem classDRow3Third_kernel :
    classIntegrateC (translatedType.conductor (classDRow3Design (1/3)))
      (translatedType.template ((classDRow3Design (1/3))).compile) (translatedType.window (classDRow3Design (1/3)))=some classDRow3ThirdKernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ (classDRow3_covers (1/3) (Or.inl rfl))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) classDRow3ThirdKernelValue
  change classIntegrateSparseC (armConductor (classDRow3Design (1/3))) (orderOneSortedExpression (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩)
    (translatedWindow (classDRow3Design (1/3)))=some classDRow3ThirdKernelValue
  have hu : List.Forall₂ (fun u v => (orderOneSortedExpression (classDRow3Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ u).integrateSparse
      (translatedWindow (classDRow3Design (1/3)))=some v) (unitResidues (armConductor (classDRow3Design (1/3)))) [classDRow3ThirdUnit1KernelValue, classDRow3ThirdUnit5KernelValue] := by
    rw [show unitResidues (armConductor (classDRow3Design (1/3))) = [1,5] by decide +kernel]
    exact .cons classDRow3Third_unit1_kernel (.cons classDRow3Third_unit5_kernel .nil)
  rw [classIntegrateSparseC_of_unitValues _ _ _ _ hu]
  decide +kernel

#print axioms classDRow3Third_kernel


def classDRow3TwoThirdsKernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-206139532017591]).headD 0) ((raw_ints% [63045218642560]).headD 0), [], [], [], []⟩

def classDRow3TwoThirdsUnit1Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-558407]).headD 0) ((raw_ints% [2042934]).headD 0), [⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [15]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


def classDRow3TwoThirdsUnit1Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-1120488845873]).headD 0) ((raw_ints% [486905292720]).headD 0), [⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-17530]).headD 0) ((raw_ints% [5133]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-251]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [58]).headD 0), Rat.divInt ((raw_ints% [-133]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [58]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-23489]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-25141]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-35407]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-23489]).headD 0) ((raw_ints% [5133]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [174]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [2131]).headD 0) ((raw_ints% [3422]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [2131]).headD 0) ((raw_ints% [3422]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [-23489]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [145]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [145]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [145]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [145]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [354]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [-66205]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [354]).headD 0), Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [-221]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-45673]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [174]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [116]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [116]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [590]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [590]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [-43063]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [232]).headD 0), Rat.divInt ((raw_ints% [-43063]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [-66205]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [232]).headD 0), Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [-221]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [71862]).headD 0), Rat.divInt ((raw_ints% [-45673]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [71862]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [354]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [354]).headD 0), Rat.divInt ((raw_ints% [45]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [45]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [319]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [41064]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [41064]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [826]).headD 0), Rat.divInt ((raw_ints% [-33755]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [348]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [319]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [826]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [319]).headD 0), Rat.divInt ((raw_ints% [-45673]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [319]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [41064]).headD 0), Rat.divInt ((raw_ints% [-45673]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [71862]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-66205]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [41064]).headD 0), Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [71862]).headD 0), Rat.divInt ((raw_ints% [-221]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [174]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [174]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [11]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [11]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [472]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [472]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [348]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [435]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1062]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1062]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [406]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


def classDRow3TwoThirdsUnit1Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-901786277893]).headD 0) ((raw_ints% [4072298811840]).headD 0), [⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [406]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [493]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [493]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [14]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [14]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [61596]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [61596]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [112926]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [112926]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [590]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [590]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [435]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [522]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [580]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [580]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [17]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [17]).headD 0), Rat.divInt ((raw_ints% [1889]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1889]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [708]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [708]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [133458]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [133458]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1298]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1298]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [522]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [609]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [82128]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [82128]).headD 0), Rat.divInt ((raw_ints% [19]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [19]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [153990]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [153990]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1534]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1534]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [609]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [696]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [20]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [82128]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [667]).headD 0), Rat.divInt ((raw_ints% [-65]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [20]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [82128]).headD 0), Rat.divInt ((raw_ints% [-10613]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [667]).headD 0), Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-65]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [26]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [174522]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [174522]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [696]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [783]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [23]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [23]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [754]).headD 0), Rat.divInt ((raw_ints% [-10613]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [944]).headD 0), Rat.divInt ((raw_ints% [-65]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [754]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [-10613]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [944]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [667]).headD 0), Rat.divInt ((raw_ints% [-65]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [667]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1770]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [26]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1770]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [26]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [15]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [102660]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [29]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [102660]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [195054]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [195054]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [783]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [3]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3TwoThirdsUnit1Parts :
    orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2 = [classDRow3TwoThirdsUnit1Band0KernelValue.2, classDRow3TwoThirdsUnit1Band1KernelValue.2, classDRow3TwoThirdsUnit1Band2KernelValue.2] := by
  decide +kernel
#print axioms classDRow3TwoThirdsUnit1Parts

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3TwoThirds_unit1_band0_kernel :
    sparseBandValue (translatedWindow (classDRow3Design (2/3))) (max 1 (translatedClosedStart ((classDRow3Design (2/3))).canonical))
      ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2).getD 0 []) = classDRow3TwoThirdsUnit1Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2).getD 0 []) = classDRow3TwoThirdsUnit1Band0KernelValue.2 := by
    rw [classDRow3TwoThirdsUnit1Parts]
    rfl
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow3TwoThirds_unit1_band0_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3TwoThirds_unit1_band1_kernel :
    sparseBandValue (translatedWindow (classDRow3Design (2/3))) (max 1 (translatedClosedStart ((classDRow3Design (2/3))).canonical))
      ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2).getD 1 []) = classDRow3TwoThirdsUnit1Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2).getD 1 []) = classDRow3TwoThirdsUnit1Band1KernelValue.2 := by
    rw [classDRow3TwoThirdsUnit1Parts]
    rfl
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow3TwoThirds_unit1_band1_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3TwoThirds_unit1_band2_kernel :
    sparseBandValue (translatedWindow (classDRow3Design (2/3))) (max 1 (translatedClosedStart ((classDRow3Design (2/3))).canonical))
      ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2).getD 2 []) = classDRow3TwoThirdsUnit1Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2).getD 2 []) = classDRow3TwoThirdsUnit1Band2KernelValue.2 := by
    rw [classDRow3TwoThirdsUnit1Parts]
    rfl
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow3TwoThirds_unit1_band2_kernel

def classDRow3TwoThirdsUnit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-663013660751]).headD 0) ((raw_ints% [237012100160]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3TwoThirds_unit1_kernel :
    (orderOneSortedExpression (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1).integrateSparse
      (translatedWindow (classDRow3Design (2/3)))=some classDRow3TwoThirdsUnit1KernelValue := by
  have hBands : List.Forall₂ (fun part value => sparseBandValue (translatedWindow (classDRow3Design (2/3))) (max 1 (translatedClosedStart ((classDRow3Design (2/3))).canonical)) part=value)
      (orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2) [classDRow3TwoThirdsUnit1Band0KernelValue, classDRow3TwoThirdsUnit1Band1KernelValue, classDRow3TwoThirdsUnit1Band2KernelValue] := by
    apply List.forall₂_of_length_eq_of_get (by rw [classDRow3TwoThirdsUnit1Parts]; rfl)
    intro i hi hj
    have hlt : i<3 := hj
    interval_cases i
    · change sparseBandValue (translatedWindow (classDRow3Design (2/3))) (max 1 (translatedClosedStart ((classDRow3Design (2/3))).canonical)) ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2)[0]) = classDRow3TwoThirdsUnit1Band0KernelValue
      rw [List.getElem_eq_getD []]
      exact classDRow3TwoThirds_unit1_band0_kernel
    · change sparseBandValue (translatedWindow (classDRow3Design (2/3))) (max 1 (translatedClosedStart ((classDRow3Design (2/3))).canonical)) ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2)[1]) = classDRow3TwoThirdsUnit1Band1KernelValue
      rw [List.getElem_eq_getD []]
      exact classDRow3TwoThirds_unit1_band1_kernel
    · change sparseBandValue (translatedWindow (classDRow3Design (2/3))) (max 1 (translatedClosedStart ((classDRow3Design (2/3))).canonical)) ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2)[2]) = classDRow3TwoThirdsUnit1Band2KernelValue
      rw [List.getElem_eq_getD []]
      exact classDRow3TwoThirds_unit1_band2_kernel
  exact GExpr.integrateSparse_of_bandValues
    (orderOneSortedExpression (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1) (translatedWindow (classDRow3Design (2/3))) (max 1 (translatedClosedStart ((classDRow3Design (2/3))).canonical))
    (orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2) [classDRow3TwoThirdsUnit1Band0KernelValue, classDRow3TwoThirdsUnit1Band1KernelValue, classDRow3TwoThirdsUnit1Band2KernelValue] (orderOneBand_packet (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1 2) hBands
    classDRow3TwoThirdsUnit1KernelValue (by decide +kernel)

#print axioms classDRow3TwoThirds_unit1_kernel

def classDRow3TwoThirdsUnit5Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-558407]).headD 0) ((raw_ints% [2042934]).headD 0), [⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [15]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


def classDRow3TwoThirdsUnit5Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-122230916683]).headD 0) ((raw_ints% [37940672160]).headD 0), [⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [-33755]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [174]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [354]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [354]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-221]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [58]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [58]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [-221]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [116]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [116]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-376]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [174]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [590]).headD 0), Rat.divInt ((raw_ints% [-33755]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [590]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-45673]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [-45673]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [203]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [203]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [30798]).headD 0), Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [-221]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [203]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [203]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [290]).headD 0), Rat.divInt ((raw_ints% [-45673]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [290]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [71862]).headD 0), Rat.divInt ((raw_ints% [-45673]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [71862]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [354]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [354]).headD 0), Rat.divInt ((raw_ints% [45]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [45]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [348]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [41064]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [826]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [41064]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [826]).headD 0), Rat.divInt ((raw_ints% [2131]).headD 0) ((raw_ints% [6844]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [2131]).headD 0) ((raw_ints% [6844]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [41064]).headD 0), Rat.divInt ((raw_ints% [-23489]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [145]).headD 0), Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [71862]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23489]).headD 0) ((raw_ints% [71862]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-66205]).headD 0) ((raw_ints% [20532]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [41064]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [145]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-10]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [377]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [377]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [174]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [174]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [472]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [472]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [348]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [435]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1062]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


def classDRow3TwoThirdsUnit5Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-13638631129309]).headD 0) ((raw_ints% [55507203370080]).headD 0), [⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1062]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [51330]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [61596]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [61596]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [12397]).headD 0) ((raw_ints% [61596]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [61596]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [435]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [435]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [464]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [464]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [112926]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [112926]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [590]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [590]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [13]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [13]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [435]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [522]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-103]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [551]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [-181]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [551]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [261]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [551]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [551]).headD 0), Rat.divInt ((raw_ints% [1889]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1889]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [16]).headD 0), Rat.divInt ((raw_ints% [-275]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [16]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [708]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [708]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [133458]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [133458]).headD 0), Rat.divInt ((raw_ints% [45]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [45]).headD 0) ((raw_ints% [236]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1298]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1298]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [522]).headD 0), Rat.divInt ((raw_ints% [-20879]).headD 0) ((raw_ints% [10266]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [609]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [82128]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [82128]).headD 0), Rat.divInt ((raw_ints% [19]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [19]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [153990]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [153990]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1534]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1534]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [609]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [319]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [609]).headD 0), Rat.divInt ((raw_ints% [-65]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [696]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [319]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [609]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [19]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [19]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [638]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [638]).headD 0), Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [92394]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [174522]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [174522]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [696]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [725]).headD 0), Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [348]).headD 0), Rat.divInt ((raw_ints% [-65]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [783]).headD 0), Rat.divInt ((raw_ints% [94]).headD 0) ((raw_ints% [725]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-22]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [47]).headD 0) ((raw_ints% [348]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [22]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [22]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [725]).headD 0), Rat.divInt ((raw_ints% [-289]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [725]).headD 0), Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [944]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [133]).headD 0) ((raw_ints% [944]).headD 0), Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1770]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [1770]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-188]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [15]).headD 0) ((raw_ints% [118]).headD 0), Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [102660]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-22]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [13223]).headD 0) ((raw_ints% [102660]).headD 0), Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [195054]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-22]).headD 0) ((raw_ints% [3]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25141]).headD 0) ((raw_ints% [195054]).headD 0), Rat.divInt ((raw_ints% [101]).headD 0) ((raw_ints% [783]).headD 0), Rat.divInt ((raw_ints% [-101]).headD 0) ((raw_ints% [87]).headD 0), Rat.divInt ((raw_ints% [-22]).headD 0) ((raw_ints% [3]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3TwoThirdsUnit5Parts :
    orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2 = [classDRow3TwoThirdsUnit5Band0KernelValue.2, classDRow3TwoThirdsUnit5Band1KernelValue.2, classDRow3TwoThirdsUnit5Band2KernelValue.2] := by
  decide +kernel
#print axioms classDRow3TwoThirdsUnit5Parts

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3TwoThirds_unit5_band0_kernel :
    sparseBandValue (translatedWindow (classDRow3Design (2/3))) (max 1 (translatedClosedStart ((classDRow3Design (2/3))).canonical))
      ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2).getD 0 []) = classDRow3TwoThirdsUnit5Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2).getD 0 []) = classDRow3TwoThirdsUnit5Band0KernelValue.2 := by
    rw [classDRow3TwoThirdsUnit5Parts]
    rfl
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow3TwoThirds_unit5_band0_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3TwoThirds_unit5_band1_kernel :
    sparseBandValue (translatedWindow (classDRow3Design (2/3))) (max 1 (translatedClosedStart ((classDRow3Design (2/3))).canonical))
      ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2).getD 1 []) = classDRow3TwoThirdsUnit5Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2).getD 1 []) = classDRow3TwoThirdsUnit5Band1KernelValue.2 := by
    rw [classDRow3TwoThirdsUnit5Parts]
    rfl
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow3TwoThirds_unit5_band1_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3TwoThirds_unit5_band2_kernel :
    sparseBandValue (translatedWindow (classDRow3Design (2/3))) (max 1 (translatedClosedStart ((classDRow3Design (2/3))).canonical))
      ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2).getD 2 []) = classDRow3TwoThirdsUnit5Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2).getD 2 []) = classDRow3TwoThirdsUnit5Band2KernelValue.2 := by
    rw [classDRow3TwoThirdsUnit5Parts]
    rfl
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow3TwoThirds_unit5_band2_kernel

def classDRow3TwoThirdsUnit5KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1282159947149]).headD 0) ((raw_ints% [342637057840]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow3TwoThirds_unit5_kernel :
    (orderOneSortedExpression (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5).integrateSparse
      (translatedWindow (classDRow3Design (2/3)))=some classDRow3TwoThirdsUnit5KernelValue := by
  have hBands : List.Forall₂ (fun part value => sparseBandValue (translatedWindow (classDRow3Design (2/3))) (max 1 (translatedClosedStart ((classDRow3Design (2/3))).canonical)) part=value)
      (orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2) [classDRow3TwoThirdsUnit5Band0KernelValue, classDRow3TwoThirdsUnit5Band1KernelValue, classDRow3TwoThirdsUnit5Band2KernelValue] := by
    apply List.forall₂_of_length_eq_of_get (by rw [classDRow3TwoThirdsUnit5Parts]; rfl)
    intro i hi hj
    have hlt : i<3 := hj
    interval_cases i
    · change sparseBandValue (translatedWindow (classDRow3Design (2/3))) (max 1 (translatedClosedStart ((classDRow3Design (2/3))).canonical)) ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2)[0]) = classDRow3TwoThirdsUnit5Band0KernelValue
      rw [List.getElem_eq_getD []]
      exact classDRow3TwoThirds_unit5_band0_kernel
    · change sparseBandValue (translatedWindow (classDRow3Design (2/3))) (max 1 (translatedClosedStart ((classDRow3Design (2/3))).canonical)) ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2)[1]) = classDRow3TwoThirdsUnit5Band1KernelValue
      rw [List.getElem_eq_getD []]
      exact classDRow3TwoThirds_unit5_band1_kernel
    · change sparseBandValue (translatedWindow (classDRow3Design (2/3))) (max 1 (translatedClosedStart ((classDRow3Design (2/3))).canonical)) ((orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2)[2]) = classDRow3TwoThirdsUnit5Band2KernelValue
      rw [List.getElem_eq_getD []]
      exact classDRow3TwoThirds_unit5_band2_kernel
  exact GExpr.integrateSparse_of_bandValues
    (orderOneSortedExpression (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5) (translatedWindow (classDRow3Design (2/3))) (max 1 (translatedClosedStart ((classDRow3Design (2/3))).canonical))
    (orderOneBandParts (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2) [classDRow3TwoThirdsUnit5Band0KernelValue, classDRow3TwoThirdsUnit5Band1KernelValue, classDRow3TwoThirdsUnit5Band2KernelValue] (orderOneBand_packet (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5 2) hBands
    classDRow3TwoThirdsUnit5KernelValue (by decide +kernel)

#print axioms classDRow3TwoThirds_unit5_kernel

theorem classDRow3TwoThirds_kernel :
    classIntegrateC (translatedType.conductor (classDRow3Design (2/3)))
      (translatedType.template ((classDRow3Design (2/3))).compile) (translatedType.window (classDRow3Design (2/3)))=some classDRow3TwoThirdsKernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ (classDRow3_covers (2/3) (Or.inr rfl))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) classDRow3TwoThirdsKernelValue
  change classIntegrateSparseC (armConductor (classDRow3Design (2/3))) (orderOneSortedExpression (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩)
    (translatedWindow (classDRow3Design (2/3)))=some classDRow3TwoThirdsKernelValue
  have hu : List.Forall₂ (fun u v => (orderOneSortedExpression (classDRow3Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(15/236)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ u).integrateSparse
      (translatedWindow (classDRow3Design (2/3)))=some v) (unitResidues (armConductor (classDRow3Design (2/3)))) [classDRow3TwoThirdsUnit1KernelValue, classDRow3TwoThirdsUnit5KernelValue] := by
    rw [show unitResidues (armConductor (classDRow3Design (2/3))) = [1,5] by decide +kernel]
    exact .cons classDRow3TwoThirds_unit1_kernel (.cons classDRow3TwoThirds_unit5_kernel .nil)
  rw [classIntegrateSparseC_of_unitValues _ _ _ _ hu]
  decide +kernel

#print axioms classDRow3TwoThirds_kernel

end CatalanCore.Uniform.ClassD
