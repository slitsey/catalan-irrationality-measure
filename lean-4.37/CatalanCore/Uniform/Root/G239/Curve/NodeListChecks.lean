module
public import CatalanCore.Uniform.Root.G239.Curve.NodeListData
public import Mathlib.Data.List.Forall2
@[expose] public section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem
def nodeListSharedCheck : Bool := decide (
      nodeListCentre.length=10 ∧ nodeListBasis.length=704 ∧
      nodeListLower.length=704 ∧ nodeListBasisMass.length=704 ∧
      nodeListRows.length=99 ∧ nodeListBounds.length=99 ∧ nodeListMasses.length=99 ∧
      powerTable nodeListCentre 8=nodeListCentrePowers ∧
      powerTable [4,4,2,2,1,3,1,1,1,1] 8=nodeListBoundPowers ∧
      powerTable [nodeListScale] 12=[nodeListScalePowers] ∧
      (List.zip nodeListBasis (List.zip nodeListLower nodeListBasisMass)).all
        (fun t => basisCheck t.1 t.2.1 t.2.2 10 11 8 nodeListCentrePowers
          nodeListBoundPowers nodeListScalePowers [1,5,5,5,5,5,5,5,5,5])=true ∧
      nodeListBasis.all (fun es => es[0]! ≤ 1)=true ∧
      (List.zip nodeListCentre (List.zip ([4,4,2,2,1,3,1,1,1,1] : List ℤ)
        ([1,5,5,5,5,5,5,5,5,5] : List ℤ))).all
        (fun t => (t.1.natAbs : ℤ)+t.2.2*nodeListDelta ≤ t.2.1*nodeListScale)=true)
theorem nodeListShared_checked : nodeListSharedCheck=true := by
  decide +kernel
theorem nodeListRow000_checked :
    nodeListRow000.length=704 ∧
      denseBounds nodeListRow000 nodeListLower=nodeListBound000 ∧
      denseMass nodeListRow000 nodeListBasisMass=nodeListMass000 := by
  decide +kernel
theorem nodeListRow001_checked :
    nodeListRow001.length=704 ∧
      denseBounds nodeListRow001 nodeListLower=nodeListBound001 ∧
      denseMass nodeListRow001 nodeListBasisMass=nodeListMass001 := by
  decide +kernel
theorem nodeListRow002_checked :
    nodeListRow002.length=704 ∧
      denseBounds nodeListRow002 nodeListLower=nodeListBound002 ∧
      denseMass nodeListRow002 nodeListBasisMass=nodeListMass002 := by
  decide +kernel
theorem nodeListRow003_checked :
    nodeListRow003.length=704 ∧
      denseBounds nodeListRow003 nodeListLower=nodeListBound003 ∧
      denseMass nodeListRow003 nodeListBasisMass=nodeListMass003 := by
  decide +kernel
theorem nodeListRow004_checked :
    nodeListRow004.length=704 ∧
      denseBounds nodeListRow004 nodeListLower=nodeListBound004 ∧
      denseMass nodeListRow004 nodeListBasisMass=nodeListMass004 := by
  decide +kernel
theorem nodeListRow005_checked :
    nodeListRow005.length=704 ∧
      denseBounds nodeListRow005 nodeListLower=nodeListBound005 ∧
      denseMass nodeListRow005 nodeListBasisMass=nodeListMass005 := by
  decide +kernel
theorem nodeListRow006_checked :
    nodeListRow006.length=704 ∧
      denseBounds nodeListRow006 nodeListLower=nodeListBound006 ∧
      denseMass nodeListRow006 nodeListBasisMass=nodeListMass006 := by
  decide +kernel
theorem nodeListRow007_checked :
    nodeListRow007.length=704 ∧
      denseBounds nodeListRow007 nodeListLower=nodeListBound007 ∧
      denseMass nodeListRow007 nodeListBasisMass=nodeListMass007 := by
  decide +kernel
theorem nodeListRow008_checked :
    nodeListRow008.length=704 ∧
      denseBounds nodeListRow008 nodeListLower=nodeListBound008 ∧
      denseMass nodeListRow008 nodeListBasisMass=nodeListMass008 := by
  decide +kernel
theorem nodeListRow009_checked :
    nodeListRow009.length=704 ∧
      denseBounds nodeListRow009 nodeListLower=nodeListBound009 ∧
      denseMass nodeListRow009 nodeListBasisMass=nodeListMass009 := by
  decide +kernel
theorem nodeListRow010_checked :
    nodeListRow010.length=704 ∧
      denseBounds nodeListRow010 nodeListLower=nodeListBound010 ∧
      denseMass nodeListRow010 nodeListBasisMass=nodeListMass010 := by
  decide +kernel
theorem nodeListRow011_checked :
    nodeListRow011.length=704 ∧
      denseBounds nodeListRow011 nodeListLower=nodeListBound011 ∧
      denseMass nodeListRow011 nodeListBasisMass=nodeListMass011 := by
  decide +kernel
theorem nodeListRow012_checked :
    nodeListRow012.length=704 ∧
      denseBounds nodeListRow012 nodeListLower=nodeListBound012 ∧
      denseMass nodeListRow012 nodeListBasisMass=nodeListMass012 := by
  decide +kernel
theorem nodeListRow013_checked :
    nodeListRow013.length=704 ∧
      denseBounds nodeListRow013 nodeListLower=nodeListBound013 ∧
      denseMass nodeListRow013 nodeListBasisMass=nodeListMass013 := by
  decide +kernel
theorem nodeListRow014_checked :
    nodeListRow014.length=704 ∧
      denseBounds nodeListRow014 nodeListLower=nodeListBound014 ∧
      denseMass nodeListRow014 nodeListBasisMass=nodeListMass014 := by
  decide +kernel
theorem nodeListRow015_checked :
    nodeListRow015.length=704 ∧
      denseBounds nodeListRow015 nodeListLower=nodeListBound015 ∧
      denseMass nodeListRow015 nodeListBasisMass=nodeListMass015 := by
  decide +kernel
theorem nodeListRow016_checked :
    nodeListRow016.length=704 ∧
      denseBounds nodeListRow016 nodeListLower=nodeListBound016 ∧
      denseMass nodeListRow016 nodeListBasisMass=nodeListMass016 := by
  decide +kernel
theorem nodeListRow017_checked :
    nodeListRow017.length=704 ∧
      denseBounds nodeListRow017 nodeListLower=nodeListBound017 ∧
      denseMass nodeListRow017 nodeListBasisMass=nodeListMass017 := by
  decide +kernel
theorem nodeListRow018_checked :
    nodeListRow018.length=704 ∧
      denseBounds nodeListRow018 nodeListLower=nodeListBound018 ∧
      denseMass nodeListRow018 nodeListBasisMass=nodeListMass018 := by
  decide +kernel
theorem nodeListRow019_checked :
    nodeListRow019.length=704 ∧
      denseBounds nodeListRow019 nodeListLower=nodeListBound019 ∧
      denseMass nodeListRow019 nodeListBasisMass=nodeListMass019 := by
  decide +kernel
theorem nodeListRow020_checked :
    nodeListRow020.length=704 ∧
      denseBounds nodeListRow020 nodeListLower=nodeListBound020 ∧
      denseMass nodeListRow020 nodeListBasisMass=nodeListMass020 := by
  decide +kernel
theorem nodeListRow021_checked :
    nodeListRow021.length=704 ∧
      denseBounds nodeListRow021 nodeListLower=nodeListBound021 ∧
      denseMass nodeListRow021 nodeListBasisMass=nodeListMass021 := by
  decide +kernel
theorem nodeListRow022_checked :
    nodeListRow022.length=704 ∧
      denseBounds nodeListRow022 nodeListLower=nodeListBound022 ∧
      denseMass nodeListRow022 nodeListBasisMass=nodeListMass022 := by
  decide +kernel
theorem nodeListRow023_checked :
    nodeListRow023.length=704 ∧
      denseBounds nodeListRow023 nodeListLower=nodeListBound023 ∧
      denseMass nodeListRow023 nodeListBasisMass=nodeListMass023 := by
  decide +kernel
theorem nodeListRow024_checked :
    nodeListRow024.length=704 ∧
      denseBounds nodeListRow024 nodeListLower=nodeListBound024 ∧
      denseMass nodeListRow024 nodeListBasisMass=nodeListMass024 := by
  decide +kernel
theorem nodeListRow025_checked :
    nodeListRow025.length=704 ∧
      denseBounds nodeListRow025 nodeListLower=nodeListBound025 ∧
      denseMass nodeListRow025 nodeListBasisMass=nodeListMass025 := by
  decide +kernel
theorem nodeListRow026_checked :
    nodeListRow026.length=704 ∧
      denseBounds nodeListRow026 nodeListLower=nodeListBound026 ∧
      denseMass nodeListRow026 nodeListBasisMass=nodeListMass026 := by
  decide +kernel
theorem nodeListRow027_checked :
    nodeListRow027.length=704 ∧
      denseBounds nodeListRow027 nodeListLower=nodeListBound027 ∧
      denseMass nodeListRow027 nodeListBasisMass=nodeListMass027 := by
  decide +kernel
theorem nodeListRow028_checked :
    nodeListRow028.length=704 ∧
      denseBounds nodeListRow028 nodeListLower=nodeListBound028 ∧
      denseMass nodeListRow028 nodeListBasisMass=nodeListMass028 := by
  decide +kernel
theorem nodeListRow029_checked :
    nodeListRow029.length=704 ∧
      denseBounds nodeListRow029 nodeListLower=nodeListBound029 ∧
      denseMass nodeListRow029 nodeListBasisMass=nodeListMass029 := by
  decide +kernel
theorem nodeListRow030_checked :
    nodeListRow030.length=704 ∧
      denseBounds nodeListRow030 nodeListLower=nodeListBound030 ∧
      denseMass nodeListRow030 nodeListBasisMass=nodeListMass030 := by
  decide +kernel
theorem nodeListRow031_checked :
    nodeListRow031.length=704 ∧
      denseBounds nodeListRow031 nodeListLower=nodeListBound031 ∧
      denseMass nodeListRow031 nodeListBasisMass=nodeListMass031 := by
  decide +kernel
theorem nodeListRow032_checked :
    nodeListRow032.length=704 ∧
      denseBounds nodeListRow032 nodeListLower=nodeListBound032 ∧
      denseMass nodeListRow032 nodeListBasisMass=nodeListMass032 := by
  decide +kernel
theorem nodeListRow033_checked :
    nodeListRow033.length=704 ∧
      denseBounds nodeListRow033 nodeListLower=nodeListBound033 ∧
      denseMass nodeListRow033 nodeListBasisMass=nodeListMass033 := by
  decide +kernel
theorem nodeListRow034_checked :
    nodeListRow034.length=704 ∧
      denseBounds nodeListRow034 nodeListLower=nodeListBound034 ∧
      denseMass nodeListRow034 nodeListBasisMass=nodeListMass034 := by
  decide +kernel
theorem nodeListRow035_checked :
    nodeListRow035.length=704 ∧
      denseBounds nodeListRow035 nodeListLower=nodeListBound035 ∧
      denseMass nodeListRow035 nodeListBasisMass=nodeListMass035 := by
  decide +kernel
theorem nodeListRow036_checked :
    nodeListRow036.length=704 ∧
      denseBounds nodeListRow036 nodeListLower=nodeListBound036 ∧
      denseMass nodeListRow036 nodeListBasisMass=nodeListMass036 := by
  decide +kernel
theorem nodeListRow037_checked :
    nodeListRow037.length=704 ∧
      denseBounds nodeListRow037 nodeListLower=nodeListBound037 ∧
      denseMass nodeListRow037 nodeListBasisMass=nodeListMass037 := by
  decide +kernel
theorem nodeListRow038_checked :
    nodeListRow038.length=704 ∧
      denseBounds nodeListRow038 nodeListLower=nodeListBound038 ∧
      denseMass nodeListRow038 nodeListBasisMass=nodeListMass038 := by
  decide +kernel
theorem nodeListRow039_checked :
    nodeListRow039.length=704 ∧
      denseBounds nodeListRow039 nodeListLower=nodeListBound039 ∧
      denseMass nodeListRow039 nodeListBasisMass=nodeListMass039 := by
  decide +kernel
theorem nodeListRow040_checked :
    nodeListRow040.length=704 ∧
      denseBounds nodeListRow040 nodeListLower=nodeListBound040 ∧
      denseMass nodeListRow040 nodeListBasisMass=nodeListMass040 := by
  decide +kernel
theorem nodeListRow041_checked :
    nodeListRow041.length=704 ∧
      denseBounds nodeListRow041 nodeListLower=nodeListBound041 ∧
      denseMass nodeListRow041 nodeListBasisMass=nodeListMass041 := by
  decide +kernel
theorem nodeListRow042_checked :
    nodeListRow042.length=704 ∧
      denseBounds nodeListRow042 nodeListLower=nodeListBound042 ∧
      denseMass nodeListRow042 nodeListBasisMass=nodeListMass042 := by
  decide +kernel
theorem nodeListRow043_checked :
    nodeListRow043.length=704 ∧
      denseBounds nodeListRow043 nodeListLower=nodeListBound043 ∧
      denseMass nodeListRow043 nodeListBasisMass=nodeListMass043 := by
  decide +kernel
theorem nodeListRow044_checked :
    nodeListRow044.length=704 ∧
      denseBounds nodeListRow044 nodeListLower=nodeListBound044 ∧
      denseMass nodeListRow044 nodeListBasisMass=nodeListMass044 := by
  decide +kernel
theorem nodeListRow045_checked :
    nodeListRow045.length=704 ∧
      denseBounds nodeListRow045 nodeListLower=nodeListBound045 ∧
      denseMass nodeListRow045 nodeListBasisMass=nodeListMass045 := by
  decide +kernel
theorem nodeListRow046_checked :
    nodeListRow046.length=704 ∧
      denseBounds nodeListRow046 nodeListLower=nodeListBound046 ∧
      denseMass nodeListRow046 nodeListBasisMass=nodeListMass046 := by
  decide +kernel
theorem nodeListRow047_checked :
    nodeListRow047.length=704 ∧
      denseBounds nodeListRow047 nodeListLower=nodeListBound047 ∧
      denseMass nodeListRow047 nodeListBasisMass=nodeListMass047 := by
  decide +kernel
theorem nodeListRow048_checked :
    nodeListRow048.length=704 ∧
      denseBounds nodeListRow048 nodeListLower=nodeListBound048 ∧
      denseMass nodeListRow048 nodeListBasisMass=nodeListMass048 := by
  decide +kernel
theorem nodeListRow049_checked :
    nodeListRow049.length=704 ∧
      denseBounds nodeListRow049 nodeListLower=nodeListBound049 ∧
      denseMass nodeListRow049 nodeListBasisMass=nodeListMass049 := by
  decide +kernel
theorem nodeListRow050_checked :
    nodeListRow050.length=704 ∧
      denseBounds nodeListRow050 nodeListLower=nodeListBound050 ∧
      denseMass nodeListRow050 nodeListBasisMass=nodeListMass050 := by
  decide +kernel
theorem nodeListRow051_checked :
    nodeListRow051.length=704 ∧
      denseBounds nodeListRow051 nodeListLower=nodeListBound051 ∧
      denseMass nodeListRow051 nodeListBasisMass=nodeListMass051 := by
  decide +kernel
theorem nodeListRow052_checked :
    nodeListRow052.length=704 ∧
      denseBounds nodeListRow052 nodeListLower=nodeListBound052 ∧
      denseMass nodeListRow052 nodeListBasisMass=nodeListMass052 := by
  decide +kernel
theorem nodeListRow053_checked :
    nodeListRow053.length=704 ∧
      denseBounds nodeListRow053 nodeListLower=nodeListBound053 ∧
      denseMass nodeListRow053 nodeListBasisMass=nodeListMass053 := by
  decide +kernel
theorem nodeListRow054_checked :
    nodeListRow054.length=704 ∧
      denseBounds nodeListRow054 nodeListLower=nodeListBound054 ∧
      denseMass nodeListRow054 nodeListBasisMass=nodeListMass054 := by
  decide +kernel
theorem nodeListRow055_checked :
    nodeListRow055.length=704 ∧
      denseBounds nodeListRow055 nodeListLower=nodeListBound055 ∧
      denseMass nodeListRow055 nodeListBasisMass=nodeListMass055 := by
  decide +kernel
theorem nodeListRow056_checked :
    nodeListRow056.length=704 ∧
      denseBounds nodeListRow056 nodeListLower=nodeListBound056 ∧
      denseMass nodeListRow056 nodeListBasisMass=nodeListMass056 := by
  decide +kernel
theorem nodeListRow057_checked :
    nodeListRow057.length=704 ∧
      denseBounds nodeListRow057 nodeListLower=nodeListBound057 ∧
      denseMass nodeListRow057 nodeListBasisMass=nodeListMass057 := by
  decide +kernel
theorem nodeListRow058_checked :
    nodeListRow058.length=704 ∧
      denseBounds nodeListRow058 nodeListLower=nodeListBound058 ∧
      denseMass nodeListRow058 nodeListBasisMass=nodeListMass058 := by
  decide +kernel
theorem nodeListRow059_checked :
    nodeListRow059.length=704 ∧
      denseBounds nodeListRow059 nodeListLower=nodeListBound059 ∧
      denseMass nodeListRow059 nodeListBasisMass=nodeListMass059 := by
  decide +kernel
theorem nodeListRow060_checked :
    nodeListRow060.length=704 ∧
      denseBounds nodeListRow060 nodeListLower=nodeListBound060 ∧
      denseMass nodeListRow060 nodeListBasisMass=nodeListMass060 := by
  decide +kernel
theorem nodeListRow061_checked :
    nodeListRow061.length=704 ∧
      denseBounds nodeListRow061 nodeListLower=nodeListBound061 ∧
      denseMass nodeListRow061 nodeListBasisMass=nodeListMass061 := by
  decide +kernel
theorem nodeListRow062_checked :
    nodeListRow062.length=704 ∧
      denseBounds nodeListRow062 nodeListLower=nodeListBound062 ∧
      denseMass nodeListRow062 nodeListBasisMass=nodeListMass062 := by
  decide +kernel
theorem nodeListRow063_checked :
    nodeListRow063.length=704 ∧
      denseBounds nodeListRow063 nodeListLower=nodeListBound063 ∧
      denseMass nodeListRow063 nodeListBasisMass=nodeListMass063 := by
  decide +kernel
theorem nodeListRow064_checked :
    nodeListRow064.length=704 ∧
      denseBounds nodeListRow064 nodeListLower=nodeListBound064 ∧
      denseMass nodeListRow064 nodeListBasisMass=nodeListMass064 := by
  decide +kernel
theorem nodeListRow065_checked :
    nodeListRow065.length=704 ∧
      denseBounds nodeListRow065 nodeListLower=nodeListBound065 ∧
      denseMass nodeListRow065 nodeListBasisMass=nodeListMass065 := by
  decide +kernel
theorem nodeListRow066_checked :
    nodeListRow066.length=704 ∧
      denseBounds nodeListRow066 nodeListLower=nodeListBound066 ∧
      denseMass nodeListRow066 nodeListBasisMass=nodeListMass066 := by
  decide +kernel
theorem nodeListRow067_checked :
    nodeListRow067.length=704 ∧
      denseBounds nodeListRow067 nodeListLower=nodeListBound067 ∧
      denseMass nodeListRow067 nodeListBasisMass=nodeListMass067 := by
  decide +kernel
theorem nodeListRow068_checked :
    nodeListRow068.length=704 ∧
      denseBounds nodeListRow068 nodeListLower=nodeListBound068 ∧
      denseMass nodeListRow068 nodeListBasisMass=nodeListMass068 := by
  decide +kernel
theorem nodeListRow069_checked :
    nodeListRow069.length=704 ∧
      denseBounds nodeListRow069 nodeListLower=nodeListBound069 ∧
      denseMass nodeListRow069 nodeListBasisMass=nodeListMass069 := by
  decide +kernel
theorem nodeListRow070_checked :
    nodeListRow070.length=704 ∧
      denseBounds nodeListRow070 nodeListLower=nodeListBound070 ∧
      denseMass nodeListRow070 nodeListBasisMass=nodeListMass070 := by
  decide +kernel
theorem nodeListRow071_checked :
    nodeListRow071.length=704 ∧
      denseBounds nodeListRow071 nodeListLower=nodeListBound071 ∧
      denseMass nodeListRow071 nodeListBasisMass=nodeListMass071 := by
  decide +kernel
theorem nodeListRow072_checked :
    nodeListRow072.length=704 ∧
      denseBounds nodeListRow072 nodeListLower=nodeListBound072 ∧
      denseMass nodeListRow072 nodeListBasisMass=nodeListMass072 := by
  decide +kernel
theorem nodeListRow073_checked :
    nodeListRow073.length=704 ∧
      denseBounds nodeListRow073 nodeListLower=nodeListBound073 ∧
      denseMass nodeListRow073 nodeListBasisMass=nodeListMass073 := by
  decide +kernel
theorem nodeListRow074_checked :
    nodeListRow074.length=704 ∧
      denseBounds nodeListRow074 nodeListLower=nodeListBound074 ∧
      denseMass nodeListRow074 nodeListBasisMass=nodeListMass074 := by
  decide +kernel
theorem nodeListRow075_checked :
    nodeListRow075.length=704 ∧
      denseBounds nodeListRow075 nodeListLower=nodeListBound075 ∧
      denseMass nodeListRow075 nodeListBasisMass=nodeListMass075 := by
  decide +kernel
theorem nodeListRow076_checked :
    nodeListRow076.length=704 ∧
      denseBounds nodeListRow076 nodeListLower=nodeListBound076 ∧
      denseMass nodeListRow076 nodeListBasisMass=nodeListMass076 := by
  decide +kernel
theorem nodeListRow077_checked :
    nodeListRow077.length=704 ∧
      denseBounds nodeListRow077 nodeListLower=nodeListBound077 ∧
      denseMass nodeListRow077 nodeListBasisMass=nodeListMass077 := by
  decide +kernel
theorem nodeListRow078_checked :
    nodeListRow078.length=704 ∧
      denseBounds nodeListRow078 nodeListLower=nodeListBound078 ∧
      denseMass nodeListRow078 nodeListBasisMass=nodeListMass078 := by
  decide +kernel
theorem nodeListRow079_checked :
    nodeListRow079.length=704 ∧
      denseBounds nodeListRow079 nodeListLower=nodeListBound079 ∧
      denseMass nodeListRow079 nodeListBasisMass=nodeListMass079 := by
  decide +kernel
theorem nodeListRow080_checked :
    nodeListRow080.length=704 ∧
      denseBounds nodeListRow080 nodeListLower=nodeListBound080 ∧
      denseMass nodeListRow080 nodeListBasisMass=nodeListMass080 := by
  decide +kernel
theorem nodeListRow081_checked :
    nodeListRow081.length=704 ∧
      denseBounds nodeListRow081 nodeListLower=nodeListBound081 ∧
      denseMass nodeListRow081 nodeListBasisMass=nodeListMass081 := by
  decide +kernel
theorem nodeListRow082_checked :
    nodeListRow082.length=704 ∧
      denseBounds nodeListRow082 nodeListLower=nodeListBound082 ∧
      denseMass nodeListRow082 nodeListBasisMass=nodeListMass082 := by
  decide +kernel
theorem nodeListRow083_checked :
    nodeListRow083.length=704 ∧
      denseBounds nodeListRow083 nodeListLower=nodeListBound083 ∧
      denseMass nodeListRow083 nodeListBasisMass=nodeListMass083 := by
  decide +kernel
theorem nodeListRow084_checked :
    nodeListRow084.length=704 ∧
      denseBounds nodeListRow084 nodeListLower=nodeListBound084 ∧
      denseMass nodeListRow084 nodeListBasisMass=nodeListMass084 := by
  decide +kernel
theorem nodeListRow085_checked :
    nodeListRow085.length=704 ∧
      denseBounds nodeListRow085 nodeListLower=nodeListBound085 ∧
      denseMass nodeListRow085 nodeListBasisMass=nodeListMass085 := by
  decide +kernel
theorem nodeListRow086_checked :
    nodeListRow086.length=704 ∧
      denseBounds nodeListRow086 nodeListLower=nodeListBound086 ∧
      denseMass nodeListRow086 nodeListBasisMass=nodeListMass086 := by
  decide +kernel
theorem nodeListRow087_checked :
    nodeListRow087.length=704 ∧
      denseBounds nodeListRow087 nodeListLower=nodeListBound087 ∧
      denseMass nodeListRow087 nodeListBasisMass=nodeListMass087 := by
  decide +kernel
theorem nodeListRow088_checked :
    nodeListRow088.length=704 ∧
      denseBounds nodeListRow088 nodeListLower=nodeListBound088 ∧
      denseMass nodeListRow088 nodeListBasisMass=nodeListMass088 := by
  decide +kernel
theorem nodeListRow089_checked :
    nodeListRow089.length=704 ∧
      denseBounds nodeListRow089 nodeListLower=nodeListBound089 ∧
      denseMass nodeListRow089 nodeListBasisMass=nodeListMass089 := by
  decide +kernel
theorem nodeListRow090_checked :
    nodeListRow090.length=704 ∧
      denseBounds nodeListRow090 nodeListLower=nodeListBound090 ∧
      denseMass nodeListRow090 nodeListBasisMass=nodeListMass090 := by
  decide +kernel
theorem nodeListRow091_checked :
    nodeListRow091.length=704 ∧
      denseBounds nodeListRow091 nodeListLower=nodeListBound091 ∧
      denseMass nodeListRow091 nodeListBasisMass=nodeListMass091 := by
  decide +kernel
theorem nodeListRow092_checked :
    nodeListRow092.length=704 ∧
      denseBounds nodeListRow092 nodeListLower=nodeListBound092 ∧
      denseMass nodeListRow092 nodeListBasisMass=nodeListMass092 := by
  decide +kernel
theorem nodeListRow093_checked :
    nodeListRow093.length=704 ∧
      denseBounds nodeListRow093 nodeListLower=nodeListBound093 ∧
      denseMass nodeListRow093 nodeListBasisMass=nodeListMass093 := by
  decide +kernel
theorem nodeListRow094_checked :
    nodeListRow094.length=704 ∧
      denseBounds nodeListRow094 nodeListLower=nodeListBound094 ∧
      denseMass nodeListRow094 nodeListBasisMass=nodeListMass094 := by
  decide +kernel
theorem nodeListRow095_checked :
    nodeListRow095.length=704 ∧
      denseBounds nodeListRow095 nodeListLower=nodeListBound095 ∧
      denseMass nodeListRow095 nodeListBasisMass=nodeListMass095 := by
  decide +kernel
theorem nodeListRow096_checked :
    nodeListRow096.length=704 ∧
      denseBounds nodeListRow096 nodeListLower=nodeListBound096 ∧
      denseMass nodeListRow096 nodeListBasisMass=nodeListMass096 := by
  decide +kernel
theorem nodeListRow097_checked :
    nodeListRow097.length=704 ∧
      denseBounds nodeListRow097 nodeListLower=nodeListBound097 ∧
      denseMass nodeListRow097 nodeListBasisMass=nodeListMass097 := by
  decide +kernel
theorem nodeListRow098_checked :
    nodeListRow098.length=704 ∧
      denseBounds nodeListRow098 nodeListLower=nodeListBound098 ∧
      denseMass nodeListRow098 nodeListBasisMass=nodeListMass098 := by
  decide +kernel
theorem nodeListRows_checked :
    List.Forall₂ (fun (r : List ℤ) (b : Bounds × ℤ) => r.length=704 ∧
      denseBounds r nodeListLower=b.1 ∧ denseMass r nodeListBasisMass=b.2)
      nodeListRows (List.zip nodeListBounds nodeListMasses) := by
  change List.Forall₂ _
    [nodeListRow000,nodeListRow001,nodeListRow002,nodeListRow003,nodeListRow004,nodeListRow005,nodeListRow006,nodeListRow007,nodeListRow008,nodeListRow009,nodeListRow010,nodeListRow011,nodeListRow012,nodeListRow013,nodeListRow014,nodeListRow015,nodeListRow016,nodeListRow017,nodeListRow018,nodeListRow019,nodeListRow020,nodeListRow021,nodeListRow022,nodeListRow023,nodeListRow024,nodeListRow025,nodeListRow026,nodeListRow027,nodeListRow028,nodeListRow029,nodeListRow030,nodeListRow031,nodeListRow032,nodeListRow033,nodeListRow034,nodeListRow035,nodeListRow036,nodeListRow037,nodeListRow038,nodeListRow039,nodeListRow040,nodeListRow041,nodeListRow042,nodeListRow043,nodeListRow044,nodeListRow045,nodeListRow046,nodeListRow047,nodeListRow048,nodeListRow049,nodeListRow050,nodeListRow051,nodeListRow052,nodeListRow053,nodeListRow054,nodeListRow055,nodeListRow056,nodeListRow057,nodeListRow058,nodeListRow059,nodeListRow060,nodeListRow061,nodeListRow062,nodeListRow063,nodeListRow064,nodeListRow065,nodeListRow066,nodeListRow067,nodeListRow068,nodeListRow069,nodeListRow070,nodeListRow071,nodeListRow072,nodeListRow073,nodeListRow074,nodeListRow075,nodeListRow076,nodeListRow077,nodeListRow078,nodeListRow079,nodeListRow080,nodeListRow081,nodeListRow082,nodeListRow083,nodeListRow084,nodeListRow085,nodeListRow086,nodeListRow087,nodeListRow088,nodeListRow089,nodeListRow090,nodeListRow091,nodeListRow092,nodeListRow093,nodeListRow094,nodeListRow095,nodeListRow096,nodeListRow097,nodeListRow098]
    [(nodeListBound000,nodeListMass000),(nodeListBound001,nodeListMass001),(nodeListBound002,nodeListMass002),(nodeListBound003,nodeListMass003),(nodeListBound004,nodeListMass004),(nodeListBound005,nodeListMass005),(nodeListBound006,nodeListMass006),(nodeListBound007,nodeListMass007),(nodeListBound008,nodeListMass008),(nodeListBound009,nodeListMass009),(nodeListBound010,nodeListMass010),(nodeListBound011,nodeListMass011),(nodeListBound012,nodeListMass012),(nodeListBound013,nodeListMass013),(nodeListBound014,nodeListMass014),(nodeListBound015,nodeListMass015),(nodeListBound016,nodeListMass016),(nodeListBound017,nodeListMass017),(nodeListBound018,nodeListMass018),(nodeListBound019,nodeListMass019),(nodeListBound020,nodeListMass020),(nodeListBound021,nodeListMass021),(nodeListBound022,nodeListMass022),(nodeListBound023,nodeListMass023),(nodeListBound024,nodeListMass024),(nodeListBound025,nodeListMass025),(nodeListBound026,nodeListMass026),(nodeListBound027,nodeListMass027),(nodeListBound028,nodeListMass028),(nodeListBound029,nodeListMass029),(nodeListBound030,nodeListMass030),(nodeListBound031,nodeListMass031),(nodeListBound032,nodeListMass032),(nodeListBound033,nodeListMass033),(nodeListBound034,nodeListMass034),(nodeListBound035,nodeListMass035),(nodeListBound036,nodeListMass036),(nodeListBound037,nodeListMass037),(nodeListBound038,nodeListMass038),(nodeListBound039,nodeListMass039),(nodeListBound040,nodeListMass040),(nodeListBound041,nodeListMass041),(nodeListBound042,nodeListMass042),(nodeListBound043,nodeListMass043),(nodeListBound044,nodeListMass044),(nodeListBound045,nodeListMass045),(nodeListBound046,nodeListMass046),(nodeListBound047,nodeListMass047),(nodeListBound048,nodeListMass048),(nodeListBound049,nodeListMass049),(nodeListBound050,nodeListMass050),(nodeListBound051,nodeListMass051),(nodeListBound052,nodeListMass052),(nodeListBound053,nodeListMass053),(nodeListBound054,nodeListMass054),(nodeListBound055,nodeListMass055),(nodeListBound056,nodeListMass056),(nodeListBound057,nodeListMass057),(nodeListBound058,nodeListMass058),(nodeListBound059,nodeListMass059),(nodeListBound060,nodeListMass060),(nodeListBound061,nodeListMass061),(nodeListBound062,nodeListMass062),(nodeListBound063,nodeListMass063),(nodeListBound064,nodeListMass064),(nodeListBound065,nodeListMass065),(nodeListBound066,nodeListMass066),(nodeListBound067,nodeListMass067),(nodeListBound068,nodeListMass068),(nodeListBound069,nodeListMass069),(nodeListBound070,nodeListMass070),(nodeListBound071,nodeListMass071),(nodeListBound072,nodeListMass072),(nodeListBound073,nodeListMass073),(nodeListBound074,nodeListMass074),(nodeListBound075,nodeListMass075),(nodeListBound076,nodeListMass076),(nodeListBound077,nodeListMass077),(nodeListBound078,nodeListMass078),(nodeListBound079,nodeListMass079),(nodeListBound080,nodeListMass080),(nodeListBound081,nodeListMass081),(nodeListBound082,nodeListMass082),(nodeListBound083,nodeListMass083),(nodeListBound084,nodeListMass084),(nodeListBound085,nodeListMass085),(nodeListBound086,nodeListMass086),(nodeListBound087,nodeListMass087),(nodeListBound088,nodeListMass088),(nodeListBound089,nodeListMass089),(nodeListBound090,nodeListMass090),(nodeListBound091,nodeListMass091),(nodeListBound092,nodeListMass092),(nodeListBound093,nodeListMass093),(nodeListBound094,nodeListMass094),(nodeListBound095,nodeListMass095),(nodeListBound096,nodeListMass096),(nodeListBound097,nodeListMass097),(nodeListBound098,nodeListMass098)]
  exact List.Forall₂.cons nodeListRow000_checked (List.Forall₂.cons nodeListRow001_checked (List.Forall₂.cons nodeListRow002_checked (List.Forall₂.cons nodeListRow003_checked (List.Forall₂.cons nodeListRow004_checked (List.Forall₂.cons nodeListRow005_checked (List.Forall₂.cons nodeListRow006_checked (List.Forall₂.cons nodeListRow007_checked (List.Forall₂.cons nodeListRow008_checked (List.Forall₂.cons nodeListRow009_checked (List.Forall₂.cons nodeListRow010_checked (List.Forall₂.cons nodeListRow011_checked (List.Forall₂.cons nodeListRow012_checked (List.Forall₂.cons nodeListRow013_checked (List.Forall₂.cons nodeListRow014_checked (List.Forall₂.cons nodeListRow015_checked (List.Forall₂.cons nodeListRow016_checked (List.Forall₂.cons nodeListRow017_checked (List.Forall₂.cons nodeListRow018_checked (List.Forall₂.cons nodeListRow019_checked (List.Forall₂.cons nodeListRow020_checked (List.Forall₂.cons nodeListRow021_checked (List.Forall₂.cons nodeListRow022_checked (List.Forall₂.cons nodeListRow023_checked (List.Forall₂.cons nodeListRow024_checked (List.Forall₂.cons nodeListRow025_checked (List.Forall₂.cons nodeListRow026_checked (List.Forall₂.cons nodeListRow027_checked (List.Forall₂.cons nodeListRow028_checked (List.Forall₂.cons nodeListRow029_checked (List.Forall₂.cons nodeListRow030_checked (List.Forall₂.cons nodeListRow031_checked (List.Forall₂.cons nodeListRow032_checked (List.Forall₂.cons nodeListRow033_checked (List.Forall₂.cons nodeListRow034_checked (List.Forall₂.cons nodeListRow035_checked (List.Forall₂.cons nodeListRow036_checked (List.Forall₂.cons nodeListRow037_checked (List.Forall₂.cons nodeListRow038_checked (List.Forall₂.cons nodeListRow039_checked (List.Forall₂.cons nodeListRow040_checked (List.Forall₂.cons nodeListRow041_checked (List.Forall₂.cons nodeListRow042_checked (List.Forall₂.cons nodeListRow043_checked (List.Forall₂.cons nodeListRow044_checked (List.Forall₂.cons nodeListRow045_checked (List.Forall₂.cons nodeListRow046_checked (List.Forall₂.cons nodeListRow047_checked (List.Forall₂.cons nodeListRow048_checked (List.Forall₂.cons nodeListRow049_checked (List.Forall₂.cons nodeListRow050_checked (List.Forall₂.cons nodeListRow051_checked (List.Forall₂.cons nodeListRow052_checked (List.Forall₂.cons nodeListRow053_checked (List.Forall₂.cons nodeListRow054_checked (List.Forall₂.cons nodeListRow055_checked (List.Forall₂.cons nodeListRow056_checked (List.Forall₂.cons nodeListRow057_checked (List.Forall₂.cons nodeListRow058_checked (List.Forall₂.cons nodeListRow059_checked (List.Forall₂.cons nodeListRow060_checked (List.Forall₂.cons nodeListRow061_checked (List.Forall₂.cons nodeListRow062_checked (List.Forall₂.cons nodeListRow063_checked (List.Forall₂.cons nodeListRow064_checked (List.Forall₂.cons nodeListRow065_checked (List.Forall₂.cons nodeListRow066_checked (List.Forall₂.cons nodeListRow067_checked (List.Forall₂.cons nodeListRow068_checked (List.Forall₂.cons nodeListRow069_checked (List.Forall₂.cons nodeListRow070_checked (List.Forall₂.cons nodeListRow071_checked (List.Forall₂.cons nodeListRow072_checked (List.Forall₂.cons nodeListRow073_checked (List.Forall₂.cons nodeListRow074_checked (List.Forall₂.cons nodeListRow075_checked (List.Forall₂.cons nodeListRow076_checked (List.Forall₂.cons nodeListRow077_checked (List.Forall₂.cons nodeListRow078_checked (List.Forall₂.cons nodeListRow079_checked (List.Forall₂.cons nodeListRow080_checked (List.Forall₂.cons nodeListRow081_checked (List.Forall₂.cons nodeListRow082_checked (List.Forall₂.cons nodeListRow083_checked (List.Forall₂.cons nodeListRow084_checked (List.Forall₂.cons nodeListRow085_checked (List.Forall₂.cons nodeListRow086_checked (List.Forall₂.cons nodeListRow087_checked (List.Forall₂.cons nodeListRow088_checked (List.Forall₂.cons nodeListRow089_checked (List.Forall₂.cons nodeListRow090_checked (List.Forall₂.cons nodeListRow091_checked (List.Forall₂.cons nodeListRow092_checked (List.Forall₂.cons nodeListRow093_checked (List.Forall₂.cons nodeListRow094_checked (List.Forall₂.cons nodeListRow095_checked (List.Forall₂.cons nodeListRow096_checked (List.Forall₂.cons nodeListRow097_checked (List.Forall₂.cons nodeListRow098_checked (List.Forall₂.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem nodeListNumerical_checked : nodeListSharedCheck=true ∧
    List.Forall₂ (fun (r : List ℤ) (b : Bounds × ℤ) => r.length=704 ∧
      denseBounds r nodeListLower=b.1 ∧ denseMass r nodeListBasisMass=b.2)
      nodeListRows (List.zip nodeListBounds nodeListMasses) :=
  ⟨nodeListShared_checked,nodeListRows_checked⟩
theorem nodeListKrawczyk_checked :
    (nodeListDenominators.length=9 ∧ nodeListDenominators.all (fun z => 0<z)=true ∧
      nodeListPreconditioner.length=9 ∧ nodeListPreconditioner.all (fun r => r.length==9)=true ∧
      nodeListInverseNumerator.length=9 ∧ nodeListInverseNumerator.all (fun r => r.length==9)=true ∧
      0<nodeListInverseDenominator ∧
      matrixProduct nodeListInverseNumerator (columnsOf 9 nodeListPreconditioner)=
        (List.range 9).map (fun i => (List.range 9).map
          (fun j => if i=j then nodeListInverseDenominator else 0)) ∧
      jacobianColumns 9 nodeListDelta nodeListBounds nodeListMasses=nodeListJacobianColumns ∧
      parameterColumn 9 nodeListBounds=nodeListParameter ∧
      (List.zip (List.range 9) nodeListPreconditioner).all (fun ia =>
        rowCheck nodeListScale nodeListDelta 5 1 10 ia.2
          ((List.zip (List.range 9) nodeListJacobianColumns).map
            (fun jc => (if ia.1=jc.1 then nodeListScale*nodeListScale else 0,jc.2)))
          (nodeListBounds.take 9) nodeListParameter)=true) := by
  decide +kernel
#print axioms nodeListNumerical_checked
#print axioms nodeListKrawczyk_checked
end CatalanCore.Uniform.Root.G239.Curve
