module
import all Init.Data.Rat.Basic
import all CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.Data
import all CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.Horner
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.HornerExecutable
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row
public meta import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.KernelDecide
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row3
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row4
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row5
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row6
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row7
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row8
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row9
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row10
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row12First
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row13Inner
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row14
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row16
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row17
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row18
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row19
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RateNormal.Horner.Checks
open SolveAux Lowner.Numbers.Box
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row3 : Bool := literalCheck (94/87) Lowner.Banded.Root.Row3.rate Lowner.Banded.Root.Row3.loss
    Lowner.Banded.Root.Row3.rateExpression Lowner.Banded.Root.Row3.rateClassification Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi RowCases.Row3.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval
inspect_reduced row3

def row4 : Bool := literalCheck (94/87) Lowner.Banded.Root.Row4.rate Lowner.Banded.Root.Row4.loss
    Lowner.Banded.Root.Row4.rateExpression Lowner.Banded.Root.Row4.rateClassification Lowner.Banded.Root.Row4.boxLo Lowner.Banded.Root.Row4.boxHi RowCases.Row4.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval
inspect_reduced row4

def row5 : Bool := literalCheck (94/87) Lowner.Banded.Root.Row5.rate Lowner.Banded.Root.Row5.loss
    Lowner.Banded.Root.Row5.rateExpression Lowner.Banded.Root.Row5.rateClassification Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi RowCases.Row5.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval
inspect_reduced row5

def row6 : Bool := literalCheck (71/64) Lowner.Banded.Root.Row6.rate Lowner.Banded.Root.Row6.loss
    Lowner.Banded.Root.Row6.rateExpression Lowner.Banded.Root.Row6.rateClassification Lowner.Banded.Root.Row6.boxLo Lowner.Banded.Root.Row6.boxHi RowCases.Row6.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval
inspect_reduced row6

def row7 : Bool := literalCheck (59/54) Lowner.Banded.Root.Row7.rate Lowner.Banded.Root.Row7.loss
    Lowner.Banded.Root.Row7.rateExpression Lowner.Banded.Root.Row7.rateClassification Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi RowCases.Row7.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval
inspect_reduced row7

def row8 : Bool := literalCheck (177/164) Lowner.Banded.Root.Row8.rate Lowner.Banded.Root.Row8.loss
    Lowner.Banded.Root.Row8.rateExpression Lowner.Banded.Root.Row8.rateClassification Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi RowCases.Row8.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval
inspect_reduced row8

def row9 : Bool := literalCheck (83/78) Lowner.Banded.Root.Row9.rate Lowner.Banded.Root.Row9.loss
    Lowner.Banded.Root.Row9.rateExpression Lowner.Banded.Root.Row9.rateClassification Lowner.Banded.Root.Row9.boxLo Lowner.Banded.Root.Row9.boxHi RowCases.Row9.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval
inspect_reduced row9

def row10 : Bool := literalCheck (17/16) Lowner.Banded.Root.Row10.rate Lowner.Banded.Root.Row10.loss
    Lowner.Banded.Root.Row10.rateExpression Lowner.Banded.Root.Row10.rateClassification Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi RowCases.Row10.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval
inspect_reduced row10

def row12First : Bool := literalCheck (15/14) Lowner.Banded.Root.Row12First.rate Lowner.Banded.Root.Row12First.loss
    Lowner.Banded.Root.Row12First.rateExpression Lowner.Banded.Root.Row12First.rateClassification Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi RowCases.Row12First.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval
inspect_reduced row12First


def row13Inner : Bool := literalCheck (15/14) Lowner.Banded.Root.Row13Inner.rate Lowner.Banded.Root.Row13Inner.loss
    Lowner.Banded.Root.Row13Inner.rateExpression Lowner.Banded.Root.Row13Inner.rateClassification Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi RowCases.Row13Inner.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval
inspect_reduced row13Inner


def row14 : Bool := literalCheck (227/213) Lowner.Banded.Root.Row14.rate Lowner.Banded.Root.Row14.loss
    Lowner.Banded.Root.Row14.rateExpression Lowner.Banded.Root.Row14.rateClassification Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi RowCases.Row14.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval
inspect_reduced row14

def row16 : Bool := literalCheck (1504/1345) Lowner.Banded.Root.Row16.rate Lowner.Banded.Root.Row16.loss
    Lowner.Banded.Root.Row16.rateExpression Lowner.Banded.Root.Row16.rateClassification Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi RowCases.Row16.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval
inspect_reduced row16

def row17 : Bool := literalCheck (576/503) Lowner.Banded.Root.Row17.rate Lowner.Banded.Root.Row17.loss
    Lowner.Banded.Root.Row17.rateExpression Lowner.Banded.Root.Row17.rateClassification Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi RowCases.Row17.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval
inspect_reduced row17

def row18 : Bool := literalCheck (3456/3209) Lowner.Banded.Root.Row18.rate Lowner.Banded.Root.Row18.loss
    Lowner.Banded.Root.Row18.rateExpression Lowner.Banded.Root.Row18.rateClassification Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi RowCases.Row18.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval
inspect_reduced row18

def row19 : Bool := literalCheck (213/200) Lowner.Banded.Root.Row19.rate Lowner.Banded.Root.Row19.loss
    Lowner.Banded.Root.Row19.rateExpression Lowner.Banded.Root.Row19.rateClassification Lowner.Banded.Root.Row19.boxLo Lowner.Banded.Root.Row19.boxHi RowCases.Row19.intervals CatalanCore.Uniform.Decay.Machine.Direct.piInterval
inspect_reduced row19

def allChecks : List Bool := [row3,row4,row5,row6,row7,row8,row9,row10,row12First,row13Inner,row14,row16,row17,row18,row19]
end CatalanCore.Uniform.Decay.Machine.Direct.RateNormal.Horner.Checks
