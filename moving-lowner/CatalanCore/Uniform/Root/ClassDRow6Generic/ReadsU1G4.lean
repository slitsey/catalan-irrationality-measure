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
def R6U1ReadsG4 : List (PlaneSymSide × PlaneSymSide) := [(⟨1,0,.level [((raw_ints% [-74640551383761487161504738496870671871775586395670827234054667060]).headD 0),((raw_ints% [-241935415375241973787900314290182352125207728200794380483550058460]).headD 0),((raw_ints% [-342337523708821912413608513497454838310059915115120730390710174473]).headD 0),((raw_ints% [-276250664471417375420546236324487211113634949074087970862786262957]).headD 0),((raw_ints% [-139070017078235246814054580991320682189935744722583512578087550810]).headD 0),((raw_ints% [-44730749296316306644722160165417036795804008807891827552597818800]).headD 0),((raw_ints% [-8977915015068228297365537489370701484073801687767392323909701500]).headD 0),((raw_ints% [-1028185531913103574099673696936256213130613523295508984306302936]).headD 0),((raw_ints% [-51446187987190777838829934495537734379141513862379910388401184]).headD 0)] [((raw_ints% [-30251020924390455355143519917214820172519781562622876654613169200]).headD 0),((raw_ints% [-81873377575598212081486724875572121080659509710094608767129181840]).headD 0),((raw_ints% [-94961550343001188691719999270675196188643530426264268032808075340]).headD 0),((raw_ints% [-61187018741749868239214480649217193073105547762288455011790336360]).headD 0),((raw_ints% [-23653785623040637956806054301710738010074798844494163743003322980]).headD 0),((raw_ints% [-5486199326273359001682582918673348955143731998428068589117264740]).headD 0),((raw_ints% [-706883763032759354469233045562382372294232305851398482969431200]).headD 0),((raw_ints% [-39032406739048466993468114931113654207970141428177792185186240]).headD 0)]⟩,⟨0,0,.zero⟩),(⟨0,0,.zero⟩,⟨0,0,.zero⟩),(⟨1,0,.level [((raw_ints% [153345045653699270458399487296190291142990903299976774000]).headD 0),((raw_ints% [-728432671566983295081015881441980069852383829230481698240]).headD 0),((raw_ints% [-2819592177803324561322390942615271729241016327563849565432]).headD 0),((raw_ints% [-3761571446426999072900173433391315148250399316336072378168]).headD 0),((raw_ints% [-2662838855141971556040491060461070842745300545920520280985]).headD 0),((raw_ints% [-1110492680631055746576120597388581742129125356318865548730]).headD 0),((raw_ints% [-275177269230875810929669891495908092454470013607841167405]).headD 0),((raw_ints% [-37651128013067746544138733139732333556775519598117365864]).headD 0),((raw_ints% [-2198347346562570231920303389486677846781558771080901136]).headD 0)] [((raw_ints% [22409397086928035147160843989593709066425087387652436000]).headD 0),((raw_ints% [-383361594428116833997839591109904713613243884760068232160]).headD 0),((raw_ints% [-968216535013724728900473328813881163015820540564489368560]).headD 0),((raw_ints% [-966855402789852845684080088369872651415877237156064547040]).headD 0),((raw_ints% [-508594597260597783296793324543136062163361358479528645470]).headD 0),((raw_ints% [-149761213259363415092640905802170045252454801814192740010]).headD 0),((raw_ints% [-23463088869820381861299475903572677244128151015690327600]).headD 0),((raw_ints% [-1529570011729416090919656638853982301964720636122908960]).headD 0)]⟩,⟨0,0,.zero⟩)]
set_option profiler true in
set_option profiler.threshold 1 in
theorem R6U1_reads_g4 : R6U1KeysG4.map (planeSymWindowRead R6U1Periods R6U1Scale R6U1Src) = R6U1ReadsG4.map some := by
  decide +kernel
#print axioms R6U1_reads_g4
end CatalanCore.Uniform.ClassD
