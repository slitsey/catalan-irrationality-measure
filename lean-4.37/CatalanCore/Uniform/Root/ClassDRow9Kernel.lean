module
public import CatalanCore.Uniform.Root.ClassDRow9
public import CatalanCore.Uniform.Content.Machine.OrderOneReduction
public import CatalanMeasure.CellCert.RawInts
public import Mathlib.Data.List.GetD
import all CatalanCore.Uniform.Content.Machine.OrderOneReduction
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineGExpr
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR Content.Generic.UR.GuardedDensity
-- checked_band_v1: actual shared source bands, checked once; original full unit/root literals retained.

def classDRow9A1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-589551607359312408885311131]).headD 0) ((raw_ints% [164271032436699238344053760]).headD 0),[],[],[],[]⟩

def classDRow9A1Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-206066349438808973]).headD 0) ((raw_ints% [35568611367569280]).headD 0),[],[],[],[]⟩

def classDRow9A1Unit1Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-3959017]).headD 0) ((raw_ints% [19714266]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A1_unit1_band0_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 1)) (max 1 (translatedClosedStart (classDRow9Design 1).canonical)) ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 0 []) = classDRow9A1Unit1Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 0 []) = classDRow9A1Unit1Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A1Unit1Band0KernelValue
#print axioms classDRow9A1_unit1_band0_kernel

def classDRow9A1Unit1Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-720446103004081]).headD 0) ((raw_ints% [132680616292224]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-6]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-166]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [20]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [20]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [11]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [11]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [16]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1248]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1248]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [16]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [16]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [819]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [819]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [21]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [21]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A1_unit1_band1_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 1)) (max 1 (translatedClosedStart (classDRow9Design 1).canonical))
      ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 1 []) = classDRow9A1Unit1Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 1 []) = classDRow9A1Unit1Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A1Unit1Band1KernelValue
#print axioms classDRow9A1_unit1_band1_kernel

def classDRow9A1Unit1Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-6229820193334477]).headD 0) ((raw_ints% [38532662314866720]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1209]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1209]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [31]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [31]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2808]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2808]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-36]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [40]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [40]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-36]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3198]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3198]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-41]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1599]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1599]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [36]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [36]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-36]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-36]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3588]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3588]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-41]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [41]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [41]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [897]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [897]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-41]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-41]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3978]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3978]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-46]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [46]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [46]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1989]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1989]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [-88]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-46]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-46]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4368]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4368]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-51]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [51]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [51]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A1_unit1_band2_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 1)) (max 1 (translatedClosedStart (classDRow9Design 1).canonical)) ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 2 []) = classDRow9A1Unit1Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 2 []) = classDRow9A1Unit1Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A1Unit1Band2KernelValue
#print axioms classDRow9A1_unit1_band2_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A1_unit1_kernel :
    (orderOneSortedExpression (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1).integrateSparse (translatedWindow (classDRow9Design 1)) = some classDRow9A1Unit1KernelValue := by
  have hCount : (orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).length=3 := by decide +kernel
  refine GExpr.integrateSparse_of_bandValues (orderOneSortedExpression (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1)
    (translatedWindow (classDRow9Design 1)) (max 1 (translatedClosedStart (classDRow9Design 1).canonical)) (orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2) [classDRow9A1Unit1Band0KernelValue, classDRow9A1Unit1Band1KernelValue, classDRow9A1Unit1Band2KernelValue] (orderOneBand_packet (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2) ?_
    classDRow9A1Unit1KernelValue ?_
  · refine List.forall₂_of_length_eq_of_get (by simpa only [List.length_cons,List.length_nil] using hCount) ?_
    intro i hi hv
    rw [← List.getD_eq_get (orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2) [] ⟨i,hi⟩]
    have hi3 : i<3 := by simpa only [List.length_cons,List.length_nil] using hv
    interval_cases i
    · exact classDRow9A1_unit1_band0_kernel
    · exact classDRow9A1_unit1_band1_kernel
    · exact classDRow9A1_unit1_band2_kernel
  · decide +kernel
#print axioms classDRow9A1Unit1KernelValue
#print axioms classDRow9A1_unit1_kernel

def classDRow9A1Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-12265297521108947535257]).headD 0) ((raw_ints% [3955626911488492880640]).headD 0),[],[],[],[]⟩

def classDRow9A1Unit3Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-3959017]).headD 0) ((raw_ints% [19714266]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A1_unit3_band0_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 1)) (max 1 (translatedClosedStart (classDRow9Design 1).canonical)) ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 0 []) = classDRow9A1Unit3Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 0 []) = classDRow9A1Unit3Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A1Unit3Band0KernelValue
#print axioms classDRow9A1_unit3_band0_kernel

def classDRow9A1Unit3Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-539442768727]).headD 0) ((raw_ints% [197824667040]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-166]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [12]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [12]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-12]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [936]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [936]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-12]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [120]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [120]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [17]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [17]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1326]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [663]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1326]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [663]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [22]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [22]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-22]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1716]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1716]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-22]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1053]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1053]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-27]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2106]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2106]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-27]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A1_unit3_band1_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 1)) (max 1 (translatedClosedStart (classDRow9Design 1).canonical)) ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 1 []) = classDRow9A1Unit3Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 1 []) = classDRow9A1Unit3Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A1Unit3Band1KernelValue
#print axioms classDRow9A1_unit3_band1_kernel

def classDRow9A1Unit3Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-2667540265567819567]).headD 0) ((raw_ints% [15512262397994089728]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [27]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [27]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2496]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2496]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-32]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2886]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2886]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-37]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1443]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1443]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [32]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [32]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-37]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [819]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [819]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [37]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [37]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3276]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3276]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-37]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-37]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3666]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3666]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-42]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [42]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [42]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1833]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1833]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-42]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-42]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [47]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [47]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-47]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4056]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4056]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-47]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [52]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [52]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2223]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2223]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A1_unit3_band2_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 1)) (max 1 (translatedClosedStart (classDRow9Design 1).canonical)) ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 2 []) = classDRow9A1Unit3Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 2 []) = classDRow9A1Unit3Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A1Unit3Band2KernelValue
#print axioms classDRow9A1_unit3_band2_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A1_unit3_kernel :
    (orderOneSortedExpression (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3).integrateSparse (translatedWindow (classDRow9Design 1)) = some classDRow9A1Unit3KernelValue := by
  have hCount : (orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).length=3 := by decide +kernel
  refine GExpr.integrateSparse_of_bandValues (orderOneSortedExpression (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3)
    (translatedWindow (classDRow9Design 1)) (max 1 (translatedClosedStart (classDRow9Design 1).canonical)) (orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2) [classDRow9A1Unit3Band0KernelValue, classDRow9A1Unit3Band1KernelValue, classDRow9A1Unit3Band2KernelValue] (orderOneBand_packet (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2) ?_
    classDRow9A1Unit3KernelValue ?_
  · refine List.forall₂_of_length_eq_of_get (by simpa only [List.length_cons,List.length_nil] using hCount) ?_
    intro i hi hv
    rw [← List.getD_eq_get (orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2) [] ⟨i,hi⟩]
    have hi3 : i<3 := by simpa only [List.length_cons,List.length_nil] using hv
    interval_cases i
    · exact classDRow9A1_unit3_band0_kernel
    · exact classDRow9A1_unit3_band1_kernel
    · exact classDRow9A1_unit3_band2_kernel
  · decide +kernel
#print axioms classDRow9A1Unit3KernelValue
#print axioms classDRow9A1_unit3_kernel

def classDRow9A1Unit7KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-35010701924764802099]).headD 0) ((raw_ints% [12816222893539857792]).headD 0),[],[],[],[]⟩

def classDRow9A1Unit7Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-3959017]).headD 0) ((raw_ints% [19714266]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A1_unit7_band0_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 1)) (max 1 (translatedClosedStart (classDRow9Design 1).canonical)) ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 0 []) = classDRow9A1Unit7Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 0 []) = classDRow9A1Unit7Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A1Unit7Band0KernelValue
#print axioms classDRow9A1_unit7_band0_kernel

def classDRow9A1Unit7Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-9976787946089]).headD 0) ((raw_ints% [4252583855520]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-11600]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-33067]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-8]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-42934]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [13]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1014]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [13]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [13]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1014]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1404]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [18]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1404]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-18]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [18]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [18]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1794]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [23]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1794]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-23]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [897]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [897]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [23]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [23]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2184]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [28]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2184]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-28]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [1645]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1645]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [20]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A1_unit7_band1_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 1)) (max 1 (translatedClosedStart (classDRow9Design 1).canonical)) ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 1 []) = classDRow9A1Unit7Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 1 []) = classDRow9A1Unit7Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A1Unit7Band1KernelValue
#print axioms classDRow9A1_unit7_band1_kernel

def classDRow9A1Unit7Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-11778785841845674963]).headD 0) ((raw_ints% [64081114467699288960]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [20]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [28]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [28]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2574]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2574]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-33]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [741]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [741]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [33]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [33]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1677]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1677]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [38]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [38]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [43]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [43]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3354]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3354]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [48]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11005]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [11005]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [53]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [48]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [48]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2067]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2067]).headD 0), Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3744]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3744]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [53]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4134]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [58]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4134]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-48]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [1131]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [1131]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A1_unit7_band2_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 1)) (max 1 (translatedClosedStart (classDRow9Design 1).canonical)) ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 2 []) = classDRow9A1Unit7Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 2 []) = classDRow9A1Unit7Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A1Unit7Band2KernelValue
#print axioms classDRow9A1_unit7_band2_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A1_unit7_kernel :
    (orderOneSortedExpression (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7).integrateSparse (translatedWindow (classDRow9Design 1)) = some classDRow9A1Unit7KernelValue := by
  have hCount : (orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).length=3 := by decide +kernel
  refine GExpr.integrateSparse_of_bandValues (orderOneSortedExpression (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7)
    (translatedWindow (classDRow9Design 1)) (max 1 (translatedClosedStart (classDRow9Design 1).canonical)) (orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2) [classDRow9A1Unit7Band0KernelValue, classDRow9A1Unit7Band1KernelValue, classDRow9A1Unit7Band2KernelValue] (orderOneBand_packet (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2) ?_
    classDRow9A1Unit7KernelValue ?_
  · refine List.forall₂_of_length_eq_of_get (by simpa only [List.length_cons,List.length_nil] using hCount) ?_
    intro i hi hv
    rw [← List.getD_eq_get (orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2) [] ⟨i,hi⟩]
    have hi3 : i<3 := by simpa only [List.length_cons,List.length_nil] using hv
    interval_cases i
    · exact classDRow9A1_unit7_band0_kernel
    · exact classDRow9A1_unit7_band1_kernel
    · exact classDRow9A1_unit7_band2_kernel
  · decide +kernel
#print axioms classDRow9A1Unit7KernelValue
#print axioms classDRow9A1_unit7_kernel

def classDRow9A1Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-23025538029017015]).headD 0) ((raw_ints% [8435425335809472]).headD 0),[],[],[],[]⟩

def classDRow9A1Unit9Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-3959017]).headD 0) ((raw_ints% [19714266]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A1_unit9_band0_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 1)) (max 1 (translatedClosedStart (classDRow9Design 1).canonical)) ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 0 []) = classDRow9A1Unit9Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 0 []) = classDRow9A1Unit9Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A1Unit9Band0KernelValue
#print axioms classDRow9A1_unit9_band0_kernel

def classDRow9A1Unit9Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-44320118395603]).headD 0) ((raw_ints% [18973066432320]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-11600]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-33067]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-42934]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1092]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1092]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-14]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [14]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [14]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [741]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [19]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [741]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [19]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1482]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [19]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1482]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [19]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [24]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [24]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1872]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1872]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [29]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1131]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1131]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A1_unit9_band1_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 1)) (max 1 (translatedClosedStart (classDRow9Design 1).canonical)) ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 1 []) = classDRow9A1Unit9Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 1 []) = classDRow9A1Unit9Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A1Unit9Band1KernelValue
#print axioms classDRow9A1_unit9_band1_kernel

def classDRow9A1Unit9Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-4044567359246123]).headD 0) ((raw_ints% [21088563339523680]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2262]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2262]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [29]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [663]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [663]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1521]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1521]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [34]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-15]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2652]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [34]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-15]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2652]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [34]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [34]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3042]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3042]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [39]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [39]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [44]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [44]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1911]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3432]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1911]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3432]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [49]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [49]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [54]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [1053]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3822]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [1053]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3822]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [54]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [54]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [49]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [59]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [49]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-88]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2301]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4212]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2301]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4212]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [59]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [59]).headD 0) ((raw_ints% [5]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A1_unit9_band2_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 1)) (max 1 (translatedClosedStart (classDRow9Design 1).canonical)) ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 2 []) = classDRow9A1Unit9Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 2 []) = classDRow9A1Unit9Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A1Unit9Band2KernelValue
#print axioms classDRow9A1_unit9_band2_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A1_unit9_kernel :
    (orderOneSortedExpression (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9).integrateSparse (translatedWindow (classDRow9Design 1)) = some classDRow9A1Unit9KernelValue := by
  have hCount : (orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).length=3 := by decide +kernel
  refine GExpr.integrateSparse_of_bandValues (orderOneSortedExpression (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9)
    (translatedWindow (classDRow9Design 1)) (max 1 (translatedClosedStart (classDRow9Design 1).canonical)) (orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2) [classDRow9A1Unit9Band0KernelValue, classDRow9A1Unit9Band1KernelValue, classDRow9A1Unit9Band2KernelValue] (orderOneBand_packet (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2) ?_
    classDRow9A1Unit9KernelValue ?_
  · refine List.forall₂_of_length_eq_of_get (by simpa only [List.length_cons,List.length_nil] using hCount) ?_
    intro i hi hv
    rw [← List.getD_eq_get (orderOneBandParts (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2) [] ⟨i,hi⟩]
    have hi3 : i<3 := by simpa only [List.length_cons,List.length_nil] using hv
    interval_cases i
    · exact classDRow9A1_unit9_band0_kernel
    · exact classDRow9A1_unit9_band1_kernel
    · exact classDRow9A1_unit9_band2_kernel
  · decide +kernel
#print axioms classDRow9A1Unit9KernelValue
#print axioms classDRow9A1_unit9_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A1_kernel :
    classIntegrateC (translatedType.conductor (classDRow9Design 1))
      (translatedType.template (classDRow9Design 1).compile) (translatedType.window (classDRow9Design 1)) = some classDRow9A1KernelValue := by
  refine classIntegrateC_of_orderOne_sorted (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩
    (classDRow9_covers 1 (by decide) (by decide)) (by rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) classDRow9A1KernelValue ?_
  change classIntegrateSparseC (armConductor (classDRow9Design 1)) (orderOneSortedExpression (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩)
    (translatedWindow (classDRow9Design 1))=some classDRow9A1KernelValue
  have hUnits : List.Forall₂ (fun u v => (orderOneSortedExpression (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ u).integrateSparse (translatedWindow (classDRow9Design 1))=some v)
      (unitResidues (armConductor (classDRow9Design 1))) [classDRow9A1Unit1KernelValue, classDRow9A1Unit3KernelValue, classDRow9A1Unit7KernelValue, classDRow9A1Unit9KernelValue] := by
    rw [show unitResidues (armConductor (classDRow9Design 1))=[1,3,7,9] by decide +kernel]
    exact (List.Forall₂.cons classDRow9A1_unit1_kernel (List.Forall₂.cons classDRow9A1_unit3_kernel (List.Forall₂.cons classDRow9A1_unit7_kernel (List.Forall₂.cons classDRow9A1_unit9_kernel List.Forall₂.nil))))
  have hClass := classIntegrateSparseC_of_unitValues (armConductor (classDRow9Design 1))
    (orderOneSortedExpression (classDRow9Design 1) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩) (translatedWindow (classDRow9Design 1)) [classDRow9A1Unit1KernelValue, classDRow9A1Unit3KernelValue, classDRow9A1Unit7KernelValue, classDRow9A1Unit9KernelValue] hUnits
  have hMean : (ClosedExpr.smul (((unitResidues (armConductor (classDRow9Design 1))).length:ℚ)⁻¹) ([classDRow9A1Unit1KernelValue, classDRow9A1Unit3KernelValue, classDRow9A1Unit7KernelValue, classDRow9A1Unit9KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids=classDRow9A1KernelValue := by decide +kernel
  simpa only [hMean] using hClass
#print axioms classDRow9A1KernelValue
#print axioms classDRow9A1_kernel

def classDRow9A2KernelValue : ClosedExpr := classDRow9A1KernelValue

def classDRow9A2Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-12265297521108947535257]).headD 0) ((raw_ints% [3955626911488492880640]).headD 0),[],[],[],[]⟩

def classDRow9A2Unit1Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-3959017]).headD 0) ((raw_ints% [19714266]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A2_unit1_band0_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 2)) (max 1 (translatedClosedStart (classDRow9Design 2).canonical)) ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 0 []) = classDRow9A2Unit1Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 0 []) = classDRow9A2Unit1Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A2Unit1Band0KernelValue
#print axioms classDRow9A2_unit1_band0_kernel

def classDRow9A2Unit1Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-539442768727]).headD 0) ((raw_ints% [197824667040]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-166]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [12]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [12]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-12]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [936]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [936]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-12]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [120]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [120]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [17]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [17]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1326]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [663]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1326]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [663]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [22]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [22]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-22]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1716]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1716]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-22]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1053]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1053]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-27]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2106]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2106]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-27]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A2_unit1_band1_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 2)) (max 1 (translatedClosedStart (classDRow9Design 2).canonical)) ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 1 []) = classDRow9A2Unit1Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 1 []) = classDRow9A2Unit1Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A2Unit1Band1KernelValue
#print axioms classDRow9A2_unit1_band1_kernel

def classDRow9A2Unit1Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-2667540265567819567]).headD 0) ((raw_ints% [15512262397994089728]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [27]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [27]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2496]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2496]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-32]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2886]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2886]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-37]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1443]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1443]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [32]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [32]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-37]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [819]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [819]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [37]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [37]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3276]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3276]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-37]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-37]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3666]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3666]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-42]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [42]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [42]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1833]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1833]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-42]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-42]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [47]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [47]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-47]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4056]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4056]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-47]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [52]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [52]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2223]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2223]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A2_unit1_band2_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 2)) (max 1 (translatedClosedStart (classDRow9Design 2).canonical)) ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 2 []) = classDRow9A2Unit1Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 2 []) = classDRow9A2Unit1Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A2Unit1Band2KernelValue
#print axioms classDRow9A2_unit1_band2_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A2_unit1_kernel :
    (orderOneSortedExpression (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1).integrateSparse (translatedWindow (classDRow9Design 2)) = some classDRow9A2Unit1KernelValue := by
  have hCount : (orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).length=3 := by decide +kernel
  refine GExpr.integrateSparse_of_bandValues (orderOneSortedExpression (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1)
    (translatedWindow (classDRow9Design 2)) (max 1 (translatedClosedStart (classDRow9Design 2).canonical)) (orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2) [classDRow9A2Unit1Band0KernelValue, classDRow9A2Unit1Band1KernelValue, classDRow9A2Unit1Band2KernelValue] (orderOneBand_packet (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2) ?_
    classDRow9A2Unit1KernelValue ?_
  · refine List.forall₂_of_length_eq_of_get (by simpa only [List.length_cons,List.length_nil] using hCount) ?_
    intro i hi hv
    rw [← List.getD_eq_get (orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2) [] ⟨i,hi⟩]
    have hi3 : i<3 := by simpa only [List.length_cons,List.length_nil] using hv
    interval_cases i
    · exact classDRow9A2_unit1_band0_kernel
    · exact classDRow9A2_unit1_band1_kernel
    · exact classDRow9A2_unit1_band2_kernel
  · decide +kernel
#print axioms classDRow9A2Unit1KernelValue
#print axioms classDRow9A2_unit1_kernel

def classDRow9A2Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-23025538029017015]).headD 0) ((raw_ints% [8435425335809472]).headD 0),[],[],[],[]⟩

def classDRow9A2Unit3Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-3959017]).headD 0) ((raw_ints% [19714266]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A2_unit3_band0_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 2)) (max 1 (translatedClosedStart (classDRow9Design 2).canonical)) ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 0 []) = classDRow9A2Unit3Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 0 []) = classDRow9A2Unit3Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A2Unit3Band0KernelValue
#print axioms classDRow9A2_unit3_band0_kernel

def classDRow9A2Unit3Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-44320118395603]).headD 0) ((raw_ints% [18973066432320]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-11600]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-33067]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-42934]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1092]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1092]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-14]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [14]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [14]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [741]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [19]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [741]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [19]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1482]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [19]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1482]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [19]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [24]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [24]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1872]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1872]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [29]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1131]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1131]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A2_unit3_band1_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 2)) (max 1 (translatedClosedStart (classDRow9Design 2).canonical)) ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 1 []) = classDRow9A2Unit3Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 1 []) = classDRow9A2Unit3Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A2Unit3Band1KernelValue
#print axioms classDRow9A2_unit3_band1_kernel

def classDRow9A2Unit3Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-4044567359246123]).headD 0) ((raw_ints% [21088563339523680]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2262]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2262]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [29]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [663]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [663]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1521]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1521]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [34]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-15]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2652]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [34]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-15]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2652]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [34]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [34]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3042]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3042]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [39]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [39]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [44]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [44]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1911]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3432]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1911]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3432]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [49]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [49]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [54]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [1053]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3822]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [1053]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3822]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [54]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [54]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [49]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [59]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [49]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-88]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2301]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4212]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2301]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4212]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [59]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [59]).headD 0) ((raw_ints% [5]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A2_unit3_band2_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 2)) (max 1 (translatedClosedStart (classDRow9Design 2).canonical)) ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 2 []) = classDRow9A2Unit3Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 2 []) = classDRow9A2Unit3Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A2Unit3Band2KernelValue
#print axioms classDRow9A2_unit3_band2_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A2_unit3_kernel :
    (orderOneSortedExpression (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3).integrateSparse (translatedWindow (classDRow9Design 2)) = some classDRow9A2Unit3KernelValue := by
  have hCount : (orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).length=3 := by decide +kernel
  refine GExpr.integrateSparse_of_bandValues (orderOneSortedExpression (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3)
    (translatedWindow (classDRow9Design 2)) (max 1 (translatedClosedStart (classDRow9Design 2).canonical)) (orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2) [classDRow9A2Unit3Band0KernelValue, classDRow9A2Unit3Band1KernelValue, classDRow9A2Unit3Band2KernelValue] (orderOneBand_packet (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2) ?_
    classDRow9A2Unit3KernelValue ?_
  · refine List.forall₂_of_length_eq_of_get (by simpa only [List.length_cons,List.length_nil] using hCount) ?_
    intro i hi hv
    rw [← List.getD_eq_get (orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2) [] ⟨i,hi⟩]
    have hi3 : i<3 := by simpa only [List.length_cons,List.length_nil] using hv
    interval_cases i
    · exact classDRow9A2_unit3_band0_kernel
    · exact classDRow9A2_unit3_band1_kernel
    · exact classDRow9A2_unit3_band2_kernel
  · decide +kernel
#print axioms classDRow9A2Unit3KernelValue
#print axioms classDRow9A2_unit3_kernel

def classDRow9A2Unit7KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-206066349438808973]).headD 0) ((raw_ints% [35568611367569280]).headD 0),[],[],[],[]⟩

def classDRow9A2Unit7Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-3959017]).headD 0) ((raw_ints% [19714266]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A2_unit7_band0_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 2)) (max 1 (translatedClosedStart (classDRow9Design 2).canonical)) ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 0 []) = classDRow9A2Unit7Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 0 []) = classDRow9A2Unit7Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A2Unit7Band0KernelValue
#print axioms classDRow9A2_unit7_band0_kernel

def classDRow9A2Unit7Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-720446103004081]).headD 0) ((raw_ints% [132680616292224]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-6]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-166]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [20]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [20]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [11]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [11]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [16]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1248]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1248]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [16]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [16]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [819]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [819]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [21]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [21]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A2_unit7_band1_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 2)) (max 1 (translatedClosedStart (classDRow9Design 2).canonical))
      ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 1 []) = classDRow9A2Unit7Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 1 []) = classDRow9A2Unit7Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A2Unit7Band1KernelValue
#print axioms classDRow9A2_unit7_band1_kernel

def classDRow9A2Unit7Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-6229820193334477]).headD 0) ((raw_ints% [38532662314866720]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1209]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1209]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [31]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [31]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2808]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2808]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-36]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [40]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [40]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-36]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3198]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3198]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-41]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1599]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1599]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [36]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [36]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-36]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-36]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3588]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3588]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-41]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [41]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [41]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [897]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [897]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-41]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-41]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3978]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3978]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-46]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [46]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [46]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1989]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1989]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [-88]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-46]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-46]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4368]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4368]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-51]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [51]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [51]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A2_unit7_band2_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 2)) (max 1 (translatedClosedStart (classDRow9Design 2).canonical)) ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 2 []) = classDRow9A2Unit7Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 2 []) = classDRow9A2Unit7Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A2Unit7Band2KernelValue
#print axioms classDRow9A2_unit7_band2_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A2_unit7_kernel :
    (orderOneSortedExpression (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7).integrateSparse (translatedWindow (classDRow9Design 2)) = some classDRow9A2Unit7KernelValue := by
  have hCount : (orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).length=3 := by decide +kernel
  refine GExpr.integrateSparse_of_bandValues (orderOneSortedExpression (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7)
    (translatedWindow (classDRow9Design 2)) (max 1 (translatedClosedStart (classDRow9Design 2).canonical)) (orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2) [classDRow9A2Unit7Band0KernelValue, classDRow9A2Unit7Band1KernelValue, classDRow9A2Unit7Band2KernelValue] (orderOneBand_packet (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2) ?_
    classDRow9A2Unit7KernelValue ?_
  · refine List.forall₂_of_length_eq_of_get (by simpa only [List.length_cons,List.length_nil] using hCount) ?_
    intro i hi hv
    rw [← List.getD_eq_get (orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2) [] ⟨i,hi⟩]
    have hi3 : i<3 := by simpa only [List.length_cons,List.length_nil] using hv
    interval_cases i
    · exact classDRow9A2_unit7_band0_kernel
    · exact classDRow9A2_unit7_band1_kernel
    · exact classDRow9A2_unit7_band2_kernel
  · decide +kernel
#print axioms classDRow9A2Unit7KernelValue
#print axioms classDRow9A2_unit7_kernel

def classDRow9A2Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-35010701924764802099]).headD 0) ((raw_ints% [12816222893539857792]).headD 0),[],[],[],[]⟩

def classDRow9A2Unit9Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-3959017]).headD 0) ((raw_ints% [19714266]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A2_unit9_band0_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 2)) (max 1 (translatedClosedStart (classDRow9Design 2).canonical)) ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 0 []) = classDRow9A2Unit9Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 0 []) = classDRow9A2Unit9Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A2Unit9Band0KernelValue
#print axioms classDRow9A2_unit9_band0_kernel

def classDRow9A2Unit9Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-9976787946089]).headD 0) ((raw_ints% [4252583855520]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-11600]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-33067]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-8]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-42934]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [13]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1014]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [13]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [13]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1014]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1404]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [18]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1404]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-18]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [18]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [18]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1794]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [23]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1794]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-23]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [897]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [897]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [23]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [23]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2184]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [28]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2184]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-28]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [1645]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1645]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [20]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A2_unit9_band1_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 2)) (max 1 (translatedClosedStart (classDRow9Design 2).canonical)) ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 1 []) = classDRow9A2Unit9Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 1 []) = classDRow9A2Unit9Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A2Unit9Band1KernelValue
#print axioms classDRow9A2_unit9_band1_kernel

def classDRow9A2Unit9Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-11778785841845674963]).headD 0) ((raw_ints% [64081114467699288960]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [20]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [28]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [28]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2574]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2574]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-33]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [741]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [741]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [33]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [33]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1677]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1677]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [38]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [38]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [43]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [43]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3354]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3354]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [48]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11005]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [11005]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [53]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [48]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [48]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2067]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2067]).headD 0), Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3744]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3744]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [53]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4134]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [58]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4134]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-48]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [1131]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [1131]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A2_unit9_band2_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 2)) (max 1 (translatedClosedStart (classDRow9Design 2).canonical)) ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 2 []) = classDRow9A2Unit9Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 2 []) = classDRow9A2Unit9Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A2Unit9Band2KernelValue
#print axioms classDRow9A2_unit9_band2_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A2_unit9_kernel :
    (orderOneSortedExpression (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9).integrateSparse (translatedWindow (classDRow9Design 2)) = some classDRow9A2Unit9KernelValue := by
  have hCount : (orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).length=3 := by decide +kernel
  refine GExpr.integrateSparse_of_bandValues (orderOneSortedExpression (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9)
    (translatedWindow (classDRow9Design 2)) (max 1 (translatedClosedStart (classDRow9Design 2).canonical)) (orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2) [classDRow9A2Unit9Band0KernelValue, classDRow9A2Unit9Band1KernelValue, classDRow9A2Unit9Band2KernelValue] (orderOneBand_packet (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2) ?_
    classDRow9A2Unit9KernelValue ?_
  · refine List.forall₂_of_length_eq_of_get (by simpa only [List.length_cons,List.length_nil] using hCount) ?_
    intro i hi hv
    rw [← List.getD_eq_get (orderOneBandParts (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2) [] ⟨i,hi⟩]
    have hi3 : i<3 := by simpa only [List.length_cons,List.length_nil] using hv
    interval_cases i
    · exact classDRow9A2_unit9_band0_kernel
    · exact classDRow9A2_unit9_band1_kernel
    · exact classDRow9A2_unit9_band2_kernel
  · decide +kernel
#print axioms classDRow9A2Unit9KernelValue
#print axioms classDRow9A2_unit9_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A2_kernel :
    classIntegrateC (translatedType.conductor (classDRow9Design 2))
      (translatedType.template (classDRow9Design 2).compile) (translatedType.window (classDRow9Design 2)) = some classDRow9A2KernelValue := by
  refine classIntegrateC_of_orderOne_sorted (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩
    (classDRow9_covers 2 (by decide) (by decide)) (by rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) classDRow9A2KernelValue ?_
  change classIntegrateSparseC (armConductor (classDRow9Design 2)) (orderOneSortedExpression (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩)
    (translatedWindow (classDRow9Design 2))=some classDRow9A2KernelValue
  have hUnits : List.Forall₂ (fun u v => (orderOneSortedExpression (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ u).integrateSparse (translatedWindow (classDRow9Design 2))=some v)
      (unitResidues (armConductor (classDRow9Design 2))) [classDRow9A2Unit1KernelValue, classDRow9A2Unit3KernelValue, classDRow9A2Unit7KernelValue, classDRow9A2Unit9KernelValue] := by
    rw [show unitResidues (armConductor (classDRow9Design 2))=[1,3,7,9] by decide +kernel]
    exact (List.Forall₂.cons classDRow9A2_unit1_kernel (List.Forall₂.cons classDRow9A2_unit3_kernel (List.Forall₂.cons classDRow9A2_unit7_kernel (List.Forall₂.cons classDRow9A2_unit9_kernel List.Forall₂.nil))))
  have hClass := classIntegrateSparseC_of_unitValues (armConductor (classDRow9Design 2))
    (orderOneSortedExpression (classDRow9Design 2) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩) (translatedWindow (classDRow9Design 2)) [classDRow9A2Unit1KernelValue, classDRow9A2Unit3KernelValue, classDRow9A2Unit7KernelValue, classDRow9A2Unit9KernelValue] hUnits
  have hMean : (ClosedExpr.smul (((unitResidues (armConductor (classDRow9Design 2))).length:ℚ)⁻¹) ([classDRow9A2Unit1KernelValue, classDRow9A2Unit3KernelValue, classDRow9A2Unit7KernelValue, classDRow9A2Unit9KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids=classDRow9A2KernelValue := by decide +kernel
  simpa only [hMean] using hClass
#print axioms classDRow9A2KernelValue
#print axioms classDRow9A2_kernel
def classDRow9A3KernelValue : ClosedExpr := classDRow9A1KernelValue

def classDRow9A3Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-35010701924764802099]).headD 0) ((raw_ints% [12816222893539857792]).headD 0),[],[],[],[]⟩

def classDRow9A3Unit1Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-3959017]).headD 0) ((raw_ints% [19714266]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A3_unit1_band0_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 3)) (max 1 (translatedClosedStart (classDRow9Design 3).canonical)) ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 0 []) = classDRow9A3Unit1Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 0 []) = classDRow9A3Unit1Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A3Unit1Band0KernelValue
#print axioms classDRow9A3_unit1_band0_kernel

def classDRow9A3Unit1Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-9976787946089]).headD 0) ((raw_ints% [4252583855520]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-11600]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-33067]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-8]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-42934]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [13]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1014]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [13]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [13]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1014]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1404]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [18]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1404]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-18]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [18]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [18]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1794]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [23]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1794]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-23]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [897]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [897]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [23]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [23]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2184]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [28]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2184]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-28]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [1645]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1645]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [20]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A3_unit1_band1_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 3)) (max 1 (translatedClosedStart (classDRow9Design 3).canonical)) ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 1 []) = classDRow9A3Unit1Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 1 []) = classDRow9A3Unit1Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A3Unit1Band1KernelValue
#print axioms classDRow9A3_unit1_band1_kernel

def classDRow9A3Unit1Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-11778785841845674963]).headD 0) ((raw_ints% [64081114467699288960]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [20]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [28]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [28]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2574]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2574]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-33]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [741]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [741]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [33]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [33]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1677]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1677]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [38]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [38]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [43]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [43]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3354]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3354]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [48]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11005]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [11005]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [53]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [48]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [48]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2067]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2067]).headD 0), Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3744]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3744]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [53]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4134]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [58]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4134]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-48]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [1131]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [1131]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A3_unit1_band2_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 3)) (max 1 (translatedClosedStart (classDRow9Design 3).canonical)) ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 2 []) = classDRow9A3Unit1Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 2 []) = classDRow9A3Unit1Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A3Unit1Band2KernelValue
#print axioms classDRow9A3_unit1_band2_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A3_unit1_kernel :
    (orderOneSortedExpression (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1).integrateSparse (translatedWindow (classDRow9Design 3)) = some classDRow9A3Unit1KernelValue := by
  have hCount : (orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).length=3 := by decide +kernel
  refine GExpr.integrateSparse_of_bandValues (orderOneSortedExpression (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1)
    (translatedWindow (classDRow9Design 3)) (max 1 (translatedClosedStart (classDRow9Design 3).canonical)) (orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2) [classDRow9A3Unit1Band0KernelValue, classDRow9A3Unit1Band1KernelValue, classDRow9A3Unit1Band2KernelValue] (orderOneBand_packet (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2) ?_
    classDRow9A3Unit1KernelValue ?_
  · refine List.forall₂_of_length_eq_of_get (by simpa only [List.length_cons,List.length_nil] using hCount) ?_
    intro i hi hv
    rw [← List.getD_eq_get (orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2) [] ⟨i,hi⟩]
    have hi3 : i<3 := by simpa only [List.length_cons,List.length_nil] using hv
    interval_cases i
    · exact classDRow9A3_unit1_band0_kernel
    · exact classDRow9A3_unit1_band1_kernel
    · exact classDRow9A3_unit1_band2_kernel
  · decide +kernel
#print axioms classDRow9A3Unit1KernelValue
#print axioms classDRow9A3_unit1_kernel

def classDRow9A3Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-206066349438808973]).headD 0) ((raw_ints% [35568611367569280]).headD 0),[],[],[],[]⟩

def classDRow9A3Unit3Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-3959017]).headD 0) ((raw_ints% [19714266]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A3_unit3_band0_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 3)) (max 1 (translatedClosedStart (classDRow9Design 3).canonical)) ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 0 []) = classDRow9A3Unit3Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 0 []) = classDRow9A3Unit3Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A3Unit3Band0KernelValue
#print axioms classDRow9A3_unit3_band0_kernel

def classDRow9A3Unit3Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-720446103004081]).headD 0) ((raw_ints% [132680616292224]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-6]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-166]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [20]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [20]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [11]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [11]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [16]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1248]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1248]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [16]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [16]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [819]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [819]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [21]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [21]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A3_unit3_band1_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 3)) (max 1 (translatedClosedStart (classDRow9Design 3).canonical))
      ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 1 []) = classDRow9A3Unit3Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 1 []) = classDRow9A3Unit3Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A3Unit3Band1KernelValue
#print axioms classDRow9A3_unit3_band1_kernel

def classDRow9A3Unit3Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-6229820193334477]).headD 0) ((raw_ints% [38532662314866720]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1209]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1209]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [31]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [31]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2808]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2808]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-36]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [40]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [40]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-36]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3198]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3198]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-41]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1599]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1599]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [36]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [36]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-36]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-36]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3588]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3588]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-41]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [41]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [41]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [897]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [897]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-41]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-41]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3978]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3978]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-46]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [46]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [46]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1989]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1989]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [-88]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-46]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-46]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4368]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4368]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-51]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [51]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [51]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A3_unit3_band2_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 3)) (max 1 (translatedClosedStart (classDRow9Design 3).canonical)) ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 2 []) = classDRow9A3Unit3Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 2 []) = classDRow9A3Unit3Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A3Unit3Band2KernelValue
#print axioms classDRow9A3_unit3_band2_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A3_unit3_kernel :
    (orderOneSortedExpression (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3).integrateSparse (translatedWindow (classDRow9Design 3)) = some classDRow9A3Unit3KernelValue := by
  have hCount : (orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).length=3 := by decide +kernel
  refine GExpr.integrateSparse_of_bandValues (orderOneSortedExpression (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3)
    (translatedWindow (classDRow9Design 3)) (max 1 (translatedClosedStart (classDRow9Design 3).canonical)) (orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2) [classDRow9A3Unit3Band0KernelValue, classDRow9A3Unit3Band1KernelValue, classDRow9A3Unit3Band2KernelValue] (orderOneBand_packet (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2) ?_
    classDRow9A3Unit3KernelValue ?_
  · refine List.forall₂_of_length_eq_of_get (by simpa only [List.length_cons,List.length_nil] using hCount) ?_
    intro i hi hv
    rw [← List.getD_eq_get (orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2) [] ⟨i,hi⟩]
    have hi3 : i<3 := by simpa only [List.length_cons,List.length_nil] using hv
    interval_cases i
    · exact classDRow9A3_unit3_band0_kernel
    · exact classDRow9A3_unit3_band1_kernel
    · exact classDRow9A3_unit3_band2_kernel
  · decide +kernel
#print axioms classDRow9A3Unit3KernelValue
#print axioms classDRow9A3_unit3_kernel

def classDRow9A3Unit7KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-23025538029017015]).headD 0) ((raw_ints% [8435425335809472]).headD 0),[],[],[],[]⟩

def classDRow9A3Unit7Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-3959017]).headD 0) ((raw_ints% [19714266]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A3_unit7_band0_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 3)) (max 1 (translatedClosedStart (classDRow9Design 3).canonical)) ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 0 []) = classDRow9A3Unit7Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 0 []) = classDRow9A3Unit7Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A3Unit7Band0KernelValue
#print axioms classDRow9A3_unit7_band0_kernel

def classDRow9A3Unit7Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-44320118395603]).headD 0) ((raw_ints% [18973066432320]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-11600]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-33067]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-42934]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1092]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1092]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-14]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [14]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [14]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [741]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [19]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [741]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [19]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1482]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [19]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1482]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [19]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [24]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [24]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1872]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1872]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [29]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1131]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1131]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A3_unit7_band1_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 3)) (max 1 (translatedClosedStart (classDRow9Design 3).canonical)) ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 1 []) = classDRow9A3Unit7Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 1 []) = classDRow9A3Unit7Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A3Unit7Band1KernelValue
#print axioms classDRow9A3_unit7_band1_kernel

def classDRow9A3Unit7Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-4044567359246123]).headD 0) ((raw_ints% [21088563339523680]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2262]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2262]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [29]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [663]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [663]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1521]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1521]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [34]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-15]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2652]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [34]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-15]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2652]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [34]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [34]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3042]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3042]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [39]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [39]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [44]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [44]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1911]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3432]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1911]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3432]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [49]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [49]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [54]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [1053]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3822]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [1053]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3822]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [54]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [54]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [49]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [59]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [49]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-88]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2301]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4212]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2301]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4212]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [59]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [59]).headD 0) ((raw_ints% [5]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A3_unit7_band2_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 3)) (max 1 (translatedClosedStart (classDRow9Design 3).canonical)) ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 2 []) = classDRow9A3Unit7Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 2 []) = classDRow9A3Unit7Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A3Unit7Band2KernelValue
#print axioms classDRow9A3_unit7_band2_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A3_unit7_kernel :
    (orderOneSortedExpression (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7).integrateSparse (translatedWindow (classDRow9Design 3)) = some classDRow9A3Unit7KernelValue := by
  have hCount : (orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).length=3 := by decide +kernel
  refine GExpr.integrateSparse_of_bandValues (orderOneSortedExpression (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7)
    (translatedWindow (classDRow9Design 3)) (max 1 (translatedClosedStart (classDRow9Design 3).canonical)) (orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2) [classDRow9A3Unit7Band0KernelValue, classDRow9A3Unit7Band1KernelValue, classDRow9A3Unit7Band2KernelValue] (orderOneBand_packet (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2) ?_
    classDRow9A3Unit7KernelValue ?_
  · refine List.forall₂_of_length_eq_of_get (by simpa only [List.length_cons,List.length_nil] using hCount) ?_
    intro i hi hv
    rw [← List.getD_eq_get (orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2) [] ⟨i,hi⟩]
    have hi3 : i<3 := by simpa only [List.length_cons,List.length_nil] using hv
    interval_cases i
    · exact classDRow9A3_unit7_band0_kernel
    · exact classDRow9A3_unit7_band1_kernel
    · exact classDRow9A3_unit7_band2_kernel
  · decide +kernel
#print axioms classDRow9A3Unit7KernelValue
#print axioms classDRow9A3_unit7_kernel

def classDRow9A3Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-12265297521108947535257]).headD 0) ((raw_ints% [3955626911488492880640]).headD 0),[],[],[],[]⟩

def classDRow9A3Unit9Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-3959017]).headD 0) ((raw_ints% [19714266]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A3_unit9_band0_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 3)) (max 1 (translatedClosedStart (classDRow9Design 3).canonical)) ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 0 []) = classDRow9A3Unit9Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 0 []) = classDRow9A3Unit9Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A3Unit9Band0KernelValue
#print axioms classDRow9A3_unit9_band0_kernel

def classDRow9A3Unit9Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-539442768727]).headD 0) ((raw_ints% [197824667040]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-166]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [12]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [12]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-12]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [936]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [936]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-12]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [120]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [120]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [17]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [17]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1326]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [663]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1326]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [663]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [22]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [22]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-22]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1716]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1716]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-22]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1053]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1053]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-27]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2106]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2106]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-27]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A3_unit9_band1_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 3)) (max 1 (translatedClosedStart (classDRow9Design 3).canonical)) ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 1 []) = classDRow9A3Unit9Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 1 []) = classDRow9A3Unit9Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A3Unit9Band1KernelValue
#print axioms classDRow9A3_unit9_band1_kernel

def classDRow9A3Unit9Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-2667540265567819567]).headD 0) ((raw_ints% [15512262397994089728]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [27]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [27]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2496]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2496]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-32]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2886]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2886]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-37]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1443]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1443]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [32]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [32]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-37]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [819]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [819]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [37]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [37]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3276]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3276]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-37]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-37]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3666]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3666]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-42]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [42]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [42]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1833]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1833]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-42]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-42]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [47]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [47]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-47]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4056]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4056]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-47]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [52]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [52]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2223]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2223]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A3_unit9_band2_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 3)) (max 1 (translatedClosedStart (classDRow9Design 3).canonical)) ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 2 []) = classDRow9A3Unit9Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 2 []) = classDRow9A3Unit9Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A3Unit9Band2KernelValue
#print axioms classDRow9A3_unit9_band2_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A3_unit9_kernel :
    (orderOneSortedExpression (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9).integrateSparse (translatedWindow (classDRow9Design 3)) = some classDRow9A3Unit9KernelValue := by
  have hCount : (orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).length=3 := by decide +kernel
  refine GExpr.integrateSparse_of_bandValues (orderOneSortedExpression (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9)
    (translatedWindow (classDRow9Design 3)) (max 1 (translatedClosedStart (classDRow9Design 3).canonical)) (orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2) [classDRow9A3Unit9Band0KernelValue, classDRow9A3Unit9Band1KernelValue, classDRow9A3Unit9Band2KernelValue] (orderOneBand_packet (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2) ?_
    classDRow9A3Unit9KernelValue ?_
  · refine List.forall₂_of_length_eq_of_get (by simpa only [List.length_cons,List.length_nil] using hCount) ?_
    intro i hi hv
    rw [← List.getD_eq_get (orderOneBandParts (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2) [] ⟨i,hi⟩]
    have hi3 : i<3 := by simpa only [List.length_cons,List.length_nil] using hv
    interval_cases i
    · exact classDRow9A3_unit9_band0_kernel
    · exact classDRow9A3_unit9_band1_kernel
    · exact classDRow9A3_unit9_band2_kernel
  · decide +kernel
#print axioms classDRow9A3Unit9KernelValue
#print axioms classDRow9A3_unit9_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A3_kernel :
    classIntegrateC (translatedType.conductor (classDRow9Design 3))
      (translatedType.template (classDRow9Design 3).compile) (translatedType.window (classDRow9Design 3)) = some classDRow9A3KernelValue := by
  refine classIntegrateC_of_orderOne_sorted (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩
    (classDRow9_covers 3 (by decide) (by decide)) (by rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) classDRow9A3KernelValue ?_
  change classIntegrateSparseC (armConductor (classDRow9Design 3)) (orderOneSortedExpression (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩)
    (translatedWindow (classDRow9Design 3))=some classDRow9A3KernelValue
  have hUnits : List.Forall₂ (fun u v => (orderOneSortedExpression (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ u).integrateSparse (translatedWindow (classDRow9Design 3))=some v)
      (unitResidues (armConductor (classDRow9Design 3))) [classDRow9A3Unit1KernelValue, classDRow9A3Unit3KernelValue, classDRow9A3Unit7KernelValue, classDRow9A3Unit9KernelValue] := by
    rw [show unitResidues (armConductor (classDRow9Design 3))=[1,3,7,9] by decide +kernel]
    exact (List.Forall₂.cons classDRow9A3_unit1_kernel (List.Forall₂.cons classDRow9A3_unit3_kernel (List.Forall₂.cons classDRow9A3_unit7_kernel (List.Forall₂.cons classDRow9A3_unit9_kernel List.Forall₂.nil))))
  have hClass := classIntegrateSparseC_of_unitValues (armConductor (classDRow9Design 3))
    (orderOneSortedExpression (classDRow9Design 3) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩) (translatedWindow (classDRow9Design 3)) [classDRow9A3Unit1KernelValue, classDRow9A3Unit3KernelValue, classDRow9A3Unit7KernelValue, classDRow9A3Unit9KernelValue] hUnits
  have hMean : (ClosedExpr.smul (((unitResidues (armConductor (classDRow9Design 3))).length:ℚ)⁻¹) ([classDRow9A3Unit1KernelValue, classDRow9A3Unit3KernelValue, classDRow9A3Unit7KernelValue, classDRow9A3Unit9KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids=classDRow9A3KernelValue := by decide +kernel
  simpa only [hMean] using hClass
#print axioms classDRow9A3KernelValue
#print axioms classDRow9A3_kernel
def classDRow9A4KernelValue : ClosedExpr := classDRow9A1KernelValue

def classDRow9A4Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-23025538029017015]).headD 0) ((raw_ints% [8435425335809472]).headD 0),[],[],[],[]⟩

def classDRow9A4Unit1Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-3959017]).headD 0) ((raw_ints% [19714266]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A4_unit1_band0_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 4)) (max 1 (translatedClosedStart (classDRow9Design 4).canonical)) ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 0 []) = classDRow9A4Unit1Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 0 []) = classDRow9A4Unit1Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A4Unit1Band0KernelValue
#print axioms classDRow9A4_unit1_band0_kernel

def classDRow9A4Unit1Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-44320118395603]).headD 0) ((raw_ints% [18973066432320]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-11600]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-33067]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-42934]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1092]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1092]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-14]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [14]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [14]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [741]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [19]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [741]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [19]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1482]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [19]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1482]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [19]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [24]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [24]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1872]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1872]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [29]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1131]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1131]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A4_unit1_band1_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 4)) (max 1 (translatedClosedStart (classDRow9Design 4).canonical)) ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 1 []) = classDRow9A4Unit1Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 1 []) = classDRow9A4Unit1Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A4Unit1Band1KernelValue
#print axioms classDRow9A4_unit1_band1_kernel

def classDRow9A4Unit1Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-4044567359246123]).headD 0) ((raw_ints% [21088563339523680]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [29]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2262]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2262]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [29]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [663]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [663]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1521]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1521]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [34]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-15]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2652]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [34]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-15]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2652]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [34]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [34]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3042]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3042]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [39]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [39]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [44]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [44]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1911]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3432]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1911]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3432]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [49]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [49]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [54]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [1053]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3822]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [1053]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3822]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [54]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [54]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [49]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [59]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [49]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-88]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2301]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4212]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2301]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4212]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [59]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [59]).headD 0) ((raw_ints% [5]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A4_unit1_band2_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 4)) (max 1 (translatedClosedStart (classDRow9Design 4).canonical)) ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 2 []) = classDRow9A4Unit1Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).getD 2 []) = classDRow9A4Unit1Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A4Unit1Band2KernelValue
#print axioms classDRow9A4_unit1_band2_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A4_unit1_kernel :
    (orderOneSortedExpression (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1).integrateSparse (translatedWindow (classDRow9Design 4)) = some classDRow9A4Unit1KernelValue := by
  have hCount : (orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2).length=3 := by decide +kernel
  refine GExpr.integrateSparse_of_bandValues (orderOneSortedExpression (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1)
    (translatedWindow (classDRow9Design 4)) (max 1 (translatedClosedStart (classDRow9Design 4).canonical)) (orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2) [classDRow9A4Unit1Band0KernelValue, classDRow9A4Unit1Band1KernelValue, classDRow9A4Unit1Band2KernelValue] (orderOneBand_packet (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2) ?_
    classDRow9A4Unit1KernelValue ?_
  · refine List.forall₂_of_length_eq_of_get (by simpa only [List.length_cons,List.length_nil] using hCount) ?_
    intro i hi hv
    rw [← List.getD_eq_get (orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 1 2) [] ⟨i,hi⟩]
    have hi3 : i<3 := by simpa only [List.length_cons,List.length_nil] using hv
    interval_cases i
    · exact classDRow9A4_unit1_band0_kernel
    · exact classDRow9A4_unit1_band1_kernel
    · exact classDRow9A4_unit1_band2_kernel
  · decide +kernel
#print axioms classDRow9A4Unit1KernelValue
#print axioms classDRow9A4_unit1_kernel

def classDRow9A4Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-35010701924764802099]).headD 0) ((raw_ints% [12816222893539857792]).headD 0),[],[],[],[]⟩

def classDRow9A4Unit3Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-3959017]).headD 0) ((raw_ints% [19714266]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A4_unit3_band0_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 4)) (max 1 (translatedClosedStart (classDRow9Design 4).canonical)) ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 0 []) = classDRow9A4Unit3Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 0 []) = classDRow9A4Unit3Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A4Unit3Band0KernelValue
#print axioms classDRow9A4_unit3_band0_kernel

def classDRow9A4Unit3Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-9976787946089]).headD 0) ((raw_ints% [4252583855520]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-21935]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-11600]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-33067]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-8]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-42934]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [13]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1014]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [13]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [13]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1014]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1404]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [18]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1404]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-18]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [18]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [18]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1794]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [23]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1794]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-23]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [897]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [897]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [23]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [23]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2184]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [28]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2184]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-28]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [1645]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1645]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [20]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A4_unit3_band1_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 4)) (max 1 (translatedClosedStart (classDRow9Design 4).canonical)) ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 1 []) = classDRow9A4Unit3Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 1 []) = classDRow9A4Unit3Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A4Unit3Band1KernelValue
#print axioms classDRow9A4_unit3_band1_kernel

def classDRow9A4Unit3Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-11778785841845674963]).headD 0) ((raw_ints% [64081114467699288960]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [20]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [28]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [28]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2574]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2574]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-33]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [741]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [741]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [33]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [33]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1677]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1677]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [38]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [38]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [43]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [43]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3354]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3354]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [48]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11005]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [11005]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [53]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [48]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [48]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-19]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2067]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2067]).headD 0), Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3744]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3744]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [53]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4134]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [58]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4134]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-48]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [1131]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [1131]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A4_unit3_band2_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 4)) (max 1 (translatedClosedStart (classDRow9Design 4).canonical)) ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 2 []) = classDRow9A4Unit3Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).getD 2 []) = classDRow9A4Unit3Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A4Unit3Band2KernelValue
#print axioms classDRow9A4_unit3_band2_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A4_unit3_kernel :
    (orderOneSortedExpression (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3).integrateSparse (translatedWindow (classDRow9Design 4)) = some classDRow9A4Unit3KernelValue := by
  have hCount : (orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2).length=3 := by decide +kernel
  refine GExpr.integrateSparse_of_bandValues (orderOneSortedExpression (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3)
    (translatedWindow (classDRow9Design 4)) (max 1 (translatedClosedStart (classDRow9Design 4).canonical)) (orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2) [classDRow9A4Unit3Band0KernelValue, classDRow9A4Unit3Band1KernelValue, classDRow9A4Unit3Band2KernelValue] (orderOneBand_packet (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2) ?_
    classDRow9A4Unit3KernelValue ?_
  · refine List.forall₂_of_length_eq_of_get (by simpa only [List.length_cons,List.length_nil] using hCount) ?_
    intro i hi hv
    rw [← List.getD_eq_get (orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 3 2) [] ⟨i,hi⟩]
    have hi3 : i<3 := by simpa only [List.length_cons,List.length_nil] using hv
    interval_cases i
    · exact classDRow9A4_unit3_band0_kernel
    · exact classDRow9A4_unit3_band1_kernel
    · exact classDRow9A4_unit3_band2_kernel
  · decide +kernel
#print axioms classDRow9A4Unit3KernelValue
#print axioms classDRow9A4_unit3_kernel

def classDRow9A4Unit7KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-12265297521108947535257]).headD 0) ((raw_ints% [3955626911488492880640]).headD 0),[],[],[],[]⟩

def classDRow9A4Unit7Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-3959017]).headD 0) ((raw_ints% [19714266]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A4_unit7_band0_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 4)) (max 1 (translatedClosedStart (classDRow9Design 4).canonical)) ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 0 []) = classDRow9A4Unit7Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 0 []) = classDRow9A4Unit7Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A4Unit7Band0KernelValue
#print axioms classDRow9A4_unit7_band0_kernel

def classDRow9A4Unit7Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-539442768727]).headD 0) ((raw_ints% [197824667040]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-166]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [12]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [12]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-12]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [936]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [936]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-12]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [120]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [120]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [17]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [17]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1326]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [663]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1326]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-17]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [663]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [22]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [22]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-22]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1716]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1716]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-22]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1053]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1053]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-27]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2106]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2106]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-27]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A4_unit7_band1_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 4)) (max 1 (translatedClosedStart (classDRow9Design 4).canonical)) ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 1 []) = classDRow9A4Unit7Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 1 []) = classDRow9A4Unit7Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A4Unit7Band1KernelValue
#print axioms classDRow9A4_unit7_band1_kernel

def classDRow9A4Unit7Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-2667540265567819567]).headD 0) ((raw_ints% [15512262397994089728]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [27]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [27]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2496]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2496]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-32]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2886]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2886]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-37]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1443]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1443]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [32]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [32]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-37]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [819]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [819]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [37]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [37]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3276]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3276]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-37]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-37]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3666]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3666]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-42]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [42]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [42]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1833]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1833]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-42]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-42]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [47]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [47]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-47]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4056]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4056]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-47]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [52]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [52]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-10664]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2223]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [2223]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [5]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A4_unit7_band2_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 4)) (max 1 (translatedClosedStart (classDRow9Design 4).canonical)) ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 2 []) = classDRow9A4Unit7Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).getD 2 []) = classDRow9A4Unit7Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A4Unit7Band2KernelValue
#print axioms classDRow9A4_unit7_band2_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A4_unit7_kernel :
    (orderOneSortedExpression (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7).integrateSparse (translatedWindow (classDRow9Design 4)) = some classDRow9A4Unit7KernelValue := by
  have hCount : (orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2).length=3 := by decide +kernel
  refine GExpr.integrateSparse_of_bandValues (orderOneSortedExpression (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7)
    (translatedWindow (classDRow9Design 4)) (max 1 (translatedClosedStart (classDRow9Design 4).canonical)) (orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2) [classDRow9A4Unit7Band0KernelValue, classDRow9A4Unit7Band1KernelValue, classDRow9A4Unit7Band2KernelValue] (orderOneBand_packet (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2) ?_
    classDRow9A4Unit7KernelValue ?_
  · refine List.forall₂_of_length_eq_of_get (by simpa only [List.length_cons,List.length_nil] using hCount) ?_
    intro i hi hv
    rw [← List.getD_eq_get (orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 7 2) [] ⟨i,hi⟩]
    have hi3 : i<3 := by simpa only [List.length_cons,List.length_nil] using hv
    interval_cases i
    · exact classDRow9A4_unit7_band0_kernel
    · exact classDRow9A4_unit7_band1_kernel
    · exact classDRow9A4_unit7_band2_kernel
  · decide +kernel
#print axioms classDRow9A4Unit7KernelValue
#print axioms classDRow9A4_unit7_kernel

def classDRow9A4Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-206066349438808973]).headD 0) ((raw_ints% [35568611367569280]).headD 0),[],[],[],[]⟩

def classDRow9A4Unit9Band0KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-3959017]).headD 0) ((raw_ints% [19714266]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A4_unit9_band0_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 4)) (max 1 (translatedClosedStart (classDRow9Design 4).canonical)) ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 0 []) = classDRow9A4Unit9Band0KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 0 []) = classDRow9A4Unit9Band0KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A4Unit9Band0KernelValue
#print axioms classDRow9A4_unit9_band0_kernel

def classDRow9A4Unit9Band1KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-720446103004081]).headD 0) ((raw_ints% [132680616292224]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-6]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-166]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [20]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [20]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [11]).headD 0), Rat.divInt ((raw_ints% [-31334]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [4387]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [11]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [-21467]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [10]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [156]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [234]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [1771]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [16]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1248]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [1248]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [16]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [16]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [69069]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [312]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [819]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [819]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2277]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [21]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [21]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [88803]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [390]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [108537]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [507]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [2783]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [21935]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [468]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A4_unit9_band1_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 4)) (max 1 (translatedClosedStart (classDRow9Design 4).canonical))
      ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 1 []) = classDRow9A4Unit9Band1KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 1 []) = classDRow9A4Unit9Band1KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A4Unit9Band1KernelValue
#print axioms classDRow9A4_unit9_band1_kernel

def classDRow9A4Unit9Band2KernelValue : ℚ × List GuardedAffineInterval :=
  ⟨Rat.divInt ((raw_ints% [-6229820193334477]).headD 0) ((raw_ints% [38532662314866720]).headD 0), [
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [128271]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1209]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1209]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [117]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [31]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [31]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0), Rat.divInt ((raw_ints% [-241]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2808]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [2808]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-36]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4640]).headD 0) ((raw_ints% [29601]).headD 0), Rat.divInt ((raw_ints% [40]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [40]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [3289]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [273]).headD 0), Rat.divInt ((raw_ints% [-20531]).headD 0) ((raw_ints% [9867]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-36]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3198]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [-161]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3198]).headD 0), Rat.divInt ((raw_ints% [-1]).headD 0) ((raw_ints% [1]).headD 0), Rat.divInt ((raw_ints% [-41]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [624]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1599]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1599]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [167739]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [36]).headD 0), Rat.divInt ((raw_ints% [-122]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [36]).headD 0), Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [106]).headD 0) ((raw_ints% [759]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [78]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-36]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [44]).headD 0) ((raw_ints% [351]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-36]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3588]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3588]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-41]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [702]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [41]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [41]).headD 0), Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [897]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [110]).headD 0) ((raw_ints% [897]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4301]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [187473]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-41]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [207207]).headD 0), Rat.divInt ((raw_ints% [22]).headD 0) ((raw_ints% [195]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-41]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3978]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [3978]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-46]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [780]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [46]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [46]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [4807]).headD 0), Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1989]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [220]).headD 0) ((raw_ints% [1989]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0), Rat.divInt ((raw_ints% [-83]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [-88]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [55]).headD 0) ((raw_ints% [546]).headD 0), Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-46]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [23200]).headD 0) ((raw_ints% [226941]).headD 0), Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-46]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4368]).headD 0), Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [-57]).headD 0) ((raw_ints% [26]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [24]).headD 0) ((raw_ints% [253]).headD 0), Rat.divInt ((raw_ints% [415]).headD 0) ((raw_ints% [4368]).headD 0), Rat.divInt ((raw_ints% [-44]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [-51]).headD 0) ((raw_ints% [5]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [83]).headD 0) ((raw_ints% [858]).headD 0), Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [51]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [51]).headD 0), Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩,
    ⟨Rat.divInt ((raw_ints% [530]).headD 0) ((raw_ints% [5313]).headD 0), Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0), Rat.divInt ((raw_ints% [-127]).headD 0) ((raw_ints% [39]).headD 0), Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0)⟩]⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A4_unit9_band2_kernel :
    sparseBandValue (translatedWindow (classDRow9Design 4)) (max 1 (translatedClosedStart (classDRow9Design 4).canonical)) ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 2 []) = classDRow9A4Unit9Band2KernelValue := by
  have hSource : ((orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).getD 2 []) = classDRow9A4Unit9Band2KernelValue.2 := by
    decide +kernel
  unfold sparseBandValue
  rw [hSource]
  decide +kernel
#print axioms classDRow9A4Unit9Band2KernelValue
#print axioms classDRow9A4_unit9_band2_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A4_unit9_kernel :
    (orderOneSortedExpression (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9).integrateSparse (translatedWindow (classDRow9Design 4)) = some classDRow9A4Unit9KernelValue := by
  have hCount : (orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2).length=3 := by decide +kernel
  refine GExpr.integrateSparse_of_bandValues (orderOneSortedExpression (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9)
    (translatedWindow (classDRow9Design 4)) (max 1 (translatedClosedStart (classDRow9Design 4).canonical)) (orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2) [classDRow9A4Unit9Band0KernelValue, classDRow9A4Unit9Band1KernelValue, classDRow9A4Unit9Band2KernelValue] (orderOneBand_packet (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2) ?_
    classDRow9A4Unit9KernelValue ?_
  · refine List.forall₂_of_length_eq_of_get (by simpa only [List.length_cons,List.length_nil] using hCount) ?_
    intro i hi hv
    rw [← List.getD_eq_get (orderOneBandParts (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ 9 2) [] ⟨i,hi⟩]
    have hi3 : i<3 := by simpa only [List.length_cons,List.length_nil] using hv
    interval_cases i
    · exact classDRow9A4_unit9_band0_kernel
    · exact classDRow9A4_unit9_band1_kernel
    · exact classDRow9A4_unit9_band2_kernel
  · decide +kernel
#print axioms classDRow9A4Unit9KernelValue
#print axioms classDRow9A4_unit9_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow9A4_kernel :
    classIntegrateC (translatedType.conductor (classDRow9Design 4))
      (translatedType.template (classDRow9Design 4).compile) (translatedType.window (classDRow9Design 4)) = some classDRow9A4KernelValue := by
  refine classIntegrateC_of_orderOne_sorted (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩
    (classDRow9_covers 4 (by decide) (by decide)) (by rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) classDRow9A4KernelValue ?_
  change classIntegrateSparseC (armConductor (classDRow9Design 4)) (orderOneSortedExpression (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩)
    (translatedWindow (classDRow9Design 4))=some classDRow9A4KernelValue
  have hUnits : List.Forall₂ (fun u v => (orderOneSortedExpression (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩ u).integrateSparse (translatedWindow (classDRow9Design 4))=some v)
      (unitResidues (armConductor (classDRow9Design 4))) [classDRow9A4Unit1KernelValue, classDRow9A4Unit3KernelValue, classDRow9A4Unit7KernelValue, classDRow9A4Unit9KernelValue] := by
    rw [show unitResidues (armConductor (classDRow9Design 4))=[1,3,7,9] by decide +kernel]
    exact (List.Forall₂.cons classDRow9A4_unit1_kernel (List.Forall₂.cons classDRow9A4_unit3_kernel (List.Forall₂.cons classDRow9A4_unit7_kernel (List.Forall₂.cons classDRow9A4_unit9_kernel List.Forall₂.nil))))
  have hClass := classIntegrateSparseC_of_unitValues (armConductor (classDRow9Design 4))
    (orderOneSortedExpression (classDRow9Design 4) ⟨(5/78)/(1+5/78),[(1/2,(12/253)/(1+5/78))]⟩) (translatedWindow (classDRow9Design 4)) [classDRow9A4Unit1KernelValue, classDRow9A4Unit3KernelValue, classDRow9A4Unit7KernelValue, classDRow9A4Unit9KernelValue] hUnits
  have hMean : (ClosedExpr.smul (((unitResidues (armConductor (classDRow9Design 4))).length:ℚ)⁻¹) ([classDRow9A4Unit1KernelValue, classDRow9A4Unit3KernelValue, classDRow9A4Unit7KernelValue, classDRow9A4Unit9KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids=classDRow9A4KernelValue := by decide +kernel
  simpa only [hMean] using hClass
#print axioms classDRow9A4KernelValue
#print axioms classDRow9A4_kernel

end CatalanCore.Uniform.ClassD
