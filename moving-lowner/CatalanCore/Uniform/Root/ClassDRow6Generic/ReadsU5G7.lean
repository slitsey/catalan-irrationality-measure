module
public import CatalanCore.Uniform.Root.ClassDRow6Generic.Common
public import CatalanCore.Uniform.Root.ClassDRow6Generic.Keys
import all CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Encode
import all CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Read
import all CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Frame
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaBlock
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmSimple
import all CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineJointRead
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffinePoly
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherLaw
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Machine.SparseCompile
import all CatalanCore.Uniform.Content.Machine.SparseIntegrate
import all CatalanCore.Uniform.Content.Machine.TailEmit
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR Content.Generic.UR.PlaneSymbolic
open Content.Generic.UR.GuardedDensity
def R6U5ReadsG7 : List (PlaneSymSide × PlaneSymSide) := [(⟨0,0,.zero⟩,⟨1,0,.level [((raw_ints% [-12098122552025415119667817916456772900078837527953107881558425545389262744]).headD 0),((raw_ints% [-198950173735030309028181612892193395461922054426878417695038501106140150830]).headD 0),((raw_ints% [-1368494718525464565846775258357861516378585217883704047962324591172562940711]).headD 0),((raw_ints% [-4931033922882577297565110378674255524407658529646086547223794988463279373716]).headD 0),((raw_ints% [-8919485091951115284733274081608605184010889027841721179045647126068062432044]).headD 0),((raw_ints% [-2455525408512162897220643456483826849614079998706836747792755419101062287296]).headD 0),((raw_ints% [23049248534584020258272144316422718255388074176881328426528209962048849872912]).headD 0),((raw_ints% [48259601293419559835556025119866695371282786494324079227093530677135719999296]).headD 0),((raw_ints% [41905619699799198382399674715640463698213791712196061288938851389460776560960]).headD 0),((raw_ints% [14187557548035246980290442955088714574294322963300835164819036953037682345984]).headD 0)] [((raw_ints% [-13652951561736529488881622647165534878416600369877927477000017883730282400]).headD 0),((raw_ints% [-192010121151021297653553107265818271558730667590028661462686427333137222760]).headD 0),((raw_ints% [-1060916808645908485495279157055665243780335691799828121451476054319388463620]).headD 0),((raw_ints% [-2612236755105071868215843739855224080712599409628878965865342689538799956640]).headD 0),((raw_ints% [-878919254368242979450522755976140740909380916970998404792540544987511207840]).headD 0),((raw_ints% [10790792021743633159083186609405006002871370194600074071637736108591725355520]).headD 0),((raw_ints% [26919068247632096204156385596953616547266232070463928680401741633865149754560]).headD 0),((raw_ints% [27384596028394633725069624539830828304782638719857362510167686013430696606720]).headD 0),((raw_ints% [10706942292641103841534418226799622529085733176306234717629819771006745661440]).headD 0)]⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩)]
set_option profiler true in
set_option profiler.threshold 1 in
theorem R6U5_reads_g7 : R6U5KeysG7.map (planeSymWindowRead R6U5Periods R6U5Scale R6U5Src) = R6U5ReadsG7.map some := by
  decide +kernel
#print axioms R6U5_reads_g7
end CatalanCore.Uniform.ClassD
