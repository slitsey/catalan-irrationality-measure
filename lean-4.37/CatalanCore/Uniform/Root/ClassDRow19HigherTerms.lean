module
public import CatalanCore.Uniform.Root.ClassDRow19Table
import all CatalanCore.Uniform.Root.ClassDRow19ReadsData
import all CatalanCore.Uniform.Root.ClassDRow19Table
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaBlock
import all CatalanCore.Uniform.Content.Generic.UR.LownerReachedDepth
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmHigher
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmSimple
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

instance r19GuardedAffineIntervalDecidableEq : DecidableEq GuardedAffineInterval := by
  intro a b
  exact decidable_of_iff
    (a.lower=b.lower ∧ a.upper=b.upper ∧ a.intercept=b.intercept ∧ a.slope=b.slope)
    (by cases a; cases b; simp only [GuardedAffineInterval.mk.injEq])

def r19FirstLit : GuardedAffineInterval :=
⟨(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)),(Rat.divInt ((raw_ints% [13]).headD 0) ((raw_ints% [200]).headD 0)),(Rat.divInt ((raw_ints% [-213]).headD 0) ((raw_ints% [50]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0))⟩
def r19RestLit : List GuardedAffineInterval := [
⟨(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [16700]).headD 0)),(Rat.divInt ((raw_ints% [-27621]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)),(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [167]).headD 0)),(Rat.divInt ((raw_ints% [-91613]).headD 0) ((raw_ints% [16700]).headD 0)),(Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [167]).headD 0)),(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [-74113]).headD 0) ((raw_ints% [16700]).headD 0)),(Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [200]).headD 0)),(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [33400]).headD 0)),(Rat.divInt ((raw_ints% [-44321]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [33400]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)),(Rat.divInt ((raw_ints% [-108313]).headD 0) ((raw_ints% [16700]).headD 0)),(Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)),(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [334]).headD 0)),(Rat.divInt ((raw_ints% [-313]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [400]).headD 0)),(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [66800]).headD 0)),(Rat.divInt ((raw_ints% [-839]).headD 0) ((raw_ints% [200]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [66800]).headD 0)),(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [200]).headD 0)),(Rat.divInt ((raw_ints% [-44321]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [334]).headD 0)),(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [400]).headD 0)),(Rat.divInt ((raw_ints% [-313]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [-2]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [300]).headD 0)),(Rat.divInt ((raw_ints% [6557]).headD 0) ((raw_ints% [16700]).headD 0)),(Rat.divInt ((raw_ints% [-44321]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [6557]).headD 0) ((raw_ints% [16700]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [2]).headD 0)),(Rat.divInt ((raw_ints% [-413]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0)),(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [501]).headD 0)),(Rat.divInt ((raw_ints% [-313]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [71]).headD 0) ((raw_ints% [200]).headD 0)),(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [100200]).headD 0)),(Rat.divInt ((raw_ints% [-839]).headD 0) ((raw_ints% [200]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [501]).headD 0)),(Rat.divInt ((raw_ints% [71]).headD 0) ((raw_ints% [200]).headD 0)),(Rat.divInt ((raw_ints% [-313]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [-3]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [100200]).headD 0)),(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [300]).headD 0)),(Rat.divInt ((raw_ints% [-44321]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [3]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [400]).headD 0)),(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [66800]).headD 0)),(Rat.divInt ((raw_ints% [-44321]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [66800]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [3]).headD 0)),(Rat.divInt ((raw_ints% [-413]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0)),(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [668]).headD 0)),(Rat.divInt ((raw_ints% [-313]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [800]).headD 0)),(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [133600]).headD 0)),(Rat.divInt ((raw_ints% [-839]).headD 0) ((raw_ints% [200]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [668]).headD 0)),(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [800]).headD 0)),(Rat.divInt ((raw_ints% [-313]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [-4]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [133600]).headD 0)),(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [400]).headD 0)),(Rat.divInt ((raw_ints% [-44321]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [4]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [500]).headD 0)),(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [83500]).headD 0)),(Rat.divInt ((raw_ints% [-44321]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [83500]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [4]).headD 0)),(Rat.divInt ((raw_ints% [-413]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)),(Rat.divInt ((raw_ints% [35]).headD 0) ((raw_ints% [167]).headD 0)),(Rat.divInt ((raw_ints% [-313]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [1000]).headD 0)),(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [167000]).headD 0)),(Rat.divInt ((raw_ints% [-839]).headD 0) ((raw_ints% [200]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [35]).headD 0) ((raw_ints% [167]).headD 0)),(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [1000]).headD 0)),(Rat.divInt ((raw_ints% [-313]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [-5]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [167000]).headD 0)),(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [500]).headD 0)),(Rat.divInt ((raw_ints% [-44321]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [5]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [600]).headD 0)),(Rat.divInt ((raw_ints% [6557]).headD 0) ((raw_ints% [33400]).headD 0)),(Rat.divInt ((raw_ints% [-44321]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [6557]).headD 0) ((raw_ints% [33400]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [5]).headD 0)),(Rat.divInt ((raw_ints% [-413]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0)),(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [116900]).headD 0)),(Rat.divInt ((raw_ints% [-35971]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [116900]).headD 0)),(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [1002]).headD 0)),(Rat.divInt ((raw_ints% [-313]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [-6]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [71]).headD 0) ((raw_ints% [400]).headD 0)),(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [200400]).headD 0)),(Rat.divInt ((raw_ints% [-839]).headD 0) ((raw_ints% [200]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [1002]).headD 0)),(Rat.divInt ((raw_ints% [71]).headD 0) ((raw_ints% [400]).headD 0)),(Rat.divInt ((raw_ints% [-313]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [-6]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [200400]).headD 0)),(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [600]).headD 0)),(Rat.divInt ((raw_ints% [-44321]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [6]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [700]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [6]).headD 0)),(Rat.divInt ((raw_ints% [-44321]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0)),(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [133600]).headD 0)),(Rat.divInt ((raw_ints% [-35971]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [133600]).headD 0)),(Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [167]).headD 0)),(Rat.divInt ((raw_ints% [-313]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [1400]).headD 0)),(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [233800]).headD 0)),(Rat.divInt ((raw_ints% [-839]).headD 0) ((raw_ints% [200]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [167]).headD 0)),(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [1400]).headD 0)),(Rat.divInt ((raw_ints% [-313]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [-7]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [233800]).headD 0)),(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [700]).headD 0)),(Rat.divInt ((raw_ints% [-44321]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [7]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [800]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [7]).headD 0)),(Rat.divInt ((raw_ints% [-44321]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [13]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [6557]).headD 0) ((raw_ints% [50100]).headD 0)),(Rat.divInt ((raw_ints% [-35971]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [6557]).headD 0) ((raw_ints% [50100]).headD 0)),(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [1336]).headD 0)),(Rat.divInt ((raw_ints% [-313]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [-8]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [1600]).headD 0)),(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [267200]).headD 0)),(Rat.divInt ((raw_ints% [-839]).headD 0) ((raw_ints% [200]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [1336]).headD 0)),(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [1600]).headD 0)),(Rat.divInt ((raw_ints% [-313]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [-8]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [267200]).headD 0)),(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [800]).headD 0)),(Rat.divInt ((raw_ints% [-44321]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [8]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [900]).headD 0)),(Rat.divInt ((raw_ints% [13]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [-35971]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0)),(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [900]).headD 0)),(Rat.divInt ((raw_ints% [-90813]).headD 0) ((raw_ints% [16700]).headD 0)),(Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [1000]).headD 0)),(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [1503]).headD 0)),(Rat.divInt ((raw_ints% [-35971]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [1503]).headD 0)),(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [167000]).headD 0)),(Rat.divInt ((raw_ints% [-163]).headD 0) ((raw_ints% [50]).headD 0)),(Rat.divInt ((raw_ints% [-8]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [71]).headD 0) ((raw_ints% [600]).headD 0)),(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [300600]).headD 0)),(Rat.divInt ((raw_ints% [-173]).headD 0) ((raw_ints% [40]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [167000]).headD 0)),(Rat.divInt ((raw_ints% [71]).headD 0) ((raw_ints% [600]).headD 0)),(Rat.divInt ((raw_ints% [-163]).headD 0) ((raw_ints% [50]).headD 0)),(Rat.divInt ((raw_ints% [-8]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [300600]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [8]).headD 0)),(Rat.divInt ((raw_ints% [-90813]).headD 0) ((raw_ints% [16700]).headD 0)),(Rat.divInt ((raw_ints% [10]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [334000]).headD 0)),(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [1000]).headD 0)),(Rat.divInt ((raw_ints% [-90813]).headD 0) ((raw_ints% [16700]).headD 0)),(Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0)),(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [334000]).headD 0)),(Rat.divInt ((raw_ints% [-26821]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [1100]).headD 0)),(Rat.divInt ((raw_ints% [35]).headD 0) ((raw_ints% [334]).headD 0)),(Rat.divInt ((raw_ints% [-35971]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [35]).headD 0) ((raw_ints% [334]).headD 0)),(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [2000]).headD 0)),(Rat.divInt ((raw_ints% [-163]).headD 0) ((raw_ints% [50]).headD 0)),(Rat.divInt ((raw_ints% [-9]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [2000]).headD 0)),(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [183700]).headD 0)),(Rat.divInt ((raw_ints% [-539]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [11]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [183700]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [9]).headD 0)),(Rat.divInt ((raw_ints% [-35171]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [367400]).headD 0)),(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [1100]).headD 0)),(Rat.divInt ((raw_ints% [-90813]).headD 0) ((raw_ints% [16700]).headD 0)),(Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)),(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [367400]).headD 0)),(Rat.divInt ((raw_ints% [-26821]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [-10]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [1200]).headD 0)),(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [1837]).headD 0)),(Rat.divInt ((raw_ints% [-35971]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [1837]).headD 0)),(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [2200]).headD 0)),(Rat.divInt ((raw_ints% [-163]).headD 0) ((raw_ints% [50]).headD 0)),(Rat.divInt ((raw_ints% [-10]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [2200]).headD 0)),(Rat.divInt ((raw_ints% [6557]).headD 0) ((raw_ints% [66800]).headD 0)),(Rat.divInt ((raw_ints% [-539]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [12]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [6557]).headD 0) ((raw_ints% [66800]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [10]).headD 0)),(Rat.divInt ((raw_ints% [-35171]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [400800]).headD 0)),(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [1200]).headD 0)),(Rat.divInt ((raw_ints% [-90813]).headD 0) ((raw_ints% [16700]).headD 0)),(Rat.divInt ((raw_ints% [13]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [11]).headD 0)),(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [400800]).headD 0)),(Rat.divInt ((raw_ints% [-26821]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [1300]).headD 0)),(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [2004]).headD 0)),(Rat.divInt ((raw_ints% [-35971]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [2004]).headD 0)),(Rat.divInt ((raw_ints% [71]).headD 0) ((raw_ints% [800]).headD 0)),(Rat.divInt ((raw_ints% [-163]).headD 0) ((raw_ints% [50]).headD 0)),(Rat.divInt ((raw_ints% [-11]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [71]).headD 0) ((raw_ints% [800]).headD 0)),(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [217100]).headD 0)),(Rat.divInt ((raw_ints% [-539]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [13]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [217100]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [11]).headD 0)),(Rat.divInt ((raw_ints% [-35171]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [12]).headD 0)),(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [233800]).headD 0)),(Rat.divInt ((raw_ints% [-439]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [434200]).headD 0)),(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [1300]).headD 0)),(Rat.divInt ((raw_ints% [-90813]).headD 0) ((raw_ints% [16700]).headD 0)),(Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [233800]).headD 0)),(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [434200]).headD 0)),(Rat.divInt ((raw_ints% [-26821]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [-12]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [1400]).headD 0)),(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [2600]).headD 0)),(Rat.divInt ((raw_ints% [-163]).headD 0) ((raw_ints% [50]).headD 0)),(Rat.divInt ((raw_ints% [-12]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [2600]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [12]).headD 0)),(Rat.divInt ((raw_ints% [-539]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [14]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [13]).headD 0)),(Rat.divInt ((raw_ints% [6557]).headD 0) ((raw_ints% [83500]).headD 0)),(Rat.divInt ((raw_ints% [-439]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [467600]).headD 0)),(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [2171]).headD 0)),(Rat.divInt ((raw_ints% [-90813]).headD 0) ((raw_ints% [16700]).headD 0)),(Rat.divInt ((raw_ints% [15]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [6557]).headD 0) ((raw_ints% [83500]).headD 0)),(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [467600]).headD 0)),(Rat.divInt ((raw_ints% [-26821]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [2171]).headD 0)),(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [1400]).headD 0)),(Rat.divInt ((raw_ints% [-439]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [1500]).headD 0)),(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [2800]).headD 0)),(Rat.divInt ((raw_ints% [-163]).headD 0) ((raw_ints% [50]).headD 0)),(Rat.divInt ((raw_ints% [-13]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [2800]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [13]).headD 0)),(Rat.divInt ((raw_ints% [-539]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [15]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [14]).headD 0)),(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [267200]).headD 0)),(Rat.divInt ((raw_ints% [-439]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [501000]).headD 0)),(Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [334]).headD 0)),(Rat.divInt ((raw_ints% [-90813]).headD 0) ((raw_ints% [16700]).headD 0)),(Rat.divInt ((raw_ints% [16]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [267200]).headD 0)),(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [501000]).headD 0)),(Rat.divInt ((raw_ints% [-26821]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [-14]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [25]).headD 0) ((raw_ints% [334]).headD 0)),(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [1500]).headD 0)),(Rat.divInt ((raw_ints% [-439]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [1600]).headD 0)),(Rat.divInt ((raw_ints% [71]).headD 0) ((raw_ints% [1000]).headD 0)),(Rat.divInt ((raw_ints% [-163]).headD 0) ((raw_ints% [50]).headD 0)),(Rat.divInt ((raw_ints% [-14]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [71]).headD 0) ((raw_ints% [1000]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [14]).headD 0)),(Rat.divInt ((raw_ints% [-539]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [16]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [15]).headD 0)),(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [283900]).headD 0)),(Rat.divInt ((raw_ints% [-439]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [534400]).headD 0)),(Rat.divInt ((raw_ints% [35]).headD 0) ((raw_ints% [501]).headD 0)),(Rat.divInt ((raw_ints% [-90813]).headD 0) ((raw_ints% [16700]).headD 0)),(Rat.divInt ((raw_ints% [17]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [19671]).headD 0) ((raw_ints% [283900]).headD 0)),(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [534400]).headD 0)),(Rat.divInt ((raw_ints% [-26821]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [-15]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [35]).headD 0) ((raw_ints% [501]).headD 0)),(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [1600]).headD 0)),(Rat.divInt ((raw_ints% [-439]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [1700]).headD 0)),(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [3200]).headD 0)),(Rat.divInt ((raw_ints% [-163]).headD 0) ((raw_ints% [50]).headD 0)),(Rat.divInt ((raw_ints% [-15]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [213]).headD 0) ((raw_ints% [3200]).headD 0)),(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [15]).headD 0)),(Rat.divInt ((raw_ints% [-539]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [17]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [13]).headD 0) ((raw_ints% [200]).headD 0)),(Rat.divInt ((raw_ints% [6557]).headD 0) ((raw_ints% [100200]).headD 0)),(Rat.divInt ((raw_ints% [-439]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [567800]).headD 0)),(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [2672]).headD 0)),(Rat.divInt ((raw_ints% [-90813]).headD 0) ((raw_ints% [16700]).headD 0)),(Rat.divInt ((raw_ints% [18]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [6557]).headD 0) ((raw_ints% [100200]).headD 0)),(Rat.divInt ((raw_ints% [37171]).headD 0) ((raw_ints% [567800]).headD 0)),(Rat.divInt ((raw_ints% [-26821]).headD 0) ((raw_ints% [8350]).headD 0)),(Rat.divInt ((raw_ints% [-16]).headD 0) ((raw_ints% [1]).headD 0))⟩,
⟨(Rat.divInt ((raw_ints% [175]).headD 0) ((raw_ints% [2672]).headD 0)),(Rat.divInt ((raw_ints% [113]).headD 0) ((raw_ints% [1700]).headD 0)),(Rat.divInt ((raw_ints% [-439]).headD 0) ((raw_ints% [100]).headD 0)),(Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0))⟩]

theorem r19_depth_ne : r19DEPTH ≠ 0 := by decide +kernel
theorem r19_grp_length : r19GRP.length = 1 := by decide +kernel

/-- The higher-order terms split into the first guarded term and one index pass. -/
theorem r19_higher_shape : r19AA.higherTerms =
    ⟨0, min r19AA.lowerEnd r19AA.upperEnd,
      -((lownerTermDepth r19AA.terms : ℚ) + 1) * (1 + r19AA.sigma), 0⟩ ::
    lownerArmIndicesTerms (-((r19DEPTH : ℚ) + 1) * (1 + r19AA.sigma)) r19VIEWS
      r19AA.periods r19REACHED r19SRC := by
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp r19_grp_length
  have hp' : r19GRP = [r19GRP.getD 0 ([], [])] := by rw [hp]; rfl
  unfold LownerArmClass.higherTerms
  change _ :: r19GRP.flatMap _ = _
  rw [hp']
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  split
  · rename_i h
    exact absurd h r19_depth_ne
  · rfl

theorem r19_first : (⟨0, min r19AA.lowerEnd r19AA.upperEnd,
    -((lownerTermDepth r19AA.terms : ℚ) + 1) * (1 + r19AA.sigma), 0⟩ : GuardedAffineInterval) =
    r19FirstLit := by
  decide +kernel

theorem r19_rest_reduce :
    lownerArmIndicesTerms (-((r19DEPTH : ℚ) + 1) * (1 + r19AA.sigma)) r19VIEWS
      r19AA.periods r19REACHED r19SRC =
    r19IndicesTermsWith (-((r19DEPTH : ℚ) + 1) * (1 + r19AA.sigma)) r19VIEWS
      19 r19REACHED r19Src r19Table := by
  rw [r19IndicesTerms_of_table _ _ _ _ _ r19Table r19Table_eq, r19_periods, r19Src_eq]

set_option profiler true in
set_option profiler.threshold 1 in
theorem r19_rest :
    r19IndicesTermsWith (-((r19DEPTH : ℚ) + 1) * (1 + r19AA.sigma)) r19VIEWS
      19 r19REACHED r19Src r19Table = r19RestLit := by
  decide +kernel

theorem r19_higher : (lownerArmClass r19DD r19MM 1).higherTerms = r19FirstLit :: r19RestLit := by
  change r19AA.higherTerms = _
  rw [r19_higher_shape, r19_rest_reduce, r19_rest, r19_first]

theorem r19_not_simple : (r19DD.collectedTerms.all fun t => t.2.1 == 1) = false := by
  decide +kernel

theorem r19_unit_val : ((1 : ℕ) : ZMod (armConductor r19DD)).val = 1 := by
  decide +kernel

/-- The signed score terms of the unit class, as a literal list of 99 terms. -/
theorem r19_class_terms : armModeClassTerms r19DD r19MM
    (((1 : ℕ) : ZMod (armConductor r19DD)).val) = r19FirstLit :: r19RestLit := by
  rw [r19_unit_val]
  unfold armModeClassTerms
  rw [r19_not_simple]
  exact r19_higher

#print axioms r19_class_terms

end CatalanCore.Uniform.ClassD

