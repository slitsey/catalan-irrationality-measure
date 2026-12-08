module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row14.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTable
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row14
open Numbers.Box
def phaseBlocks : List (Phase.Block n) := [
  .charge (-4/27) 2 true [0,0,0,0,(11809/9482973),(689668/9482973),(9398882/9482973),(-92812/44943),1] [true,true,true,true],
  .band true 0 false false (-147234/1000000) [false,true,true,true] [true,true] [true,true],
  .charge (-7/211) 2 true [0,0,0,0,(3856/155277),(44792/155277),(27011/51759),(-3518/1917),1] [false,false,true,true],
  .charge 0 4 true [(188944/6913087317),(13585432/6913087317),(307959161/6913087317),(2219593172/6913087317),(924504278/2304362439),(-715460/404487),1] [false,false,true,true],
  .band false 2 false true (4/5) [false,false,false,true] [true,true] [true,true],
  .charge 1 1 false [0,0,0,0,(-188944/6913087317),(-13774376/6913087317),(-321733537/6913087317),(-847108903/2304362439),(-310973/404487),1] [false,false,false,false],
  .charge (241/213) 1 false [0,0,0,0,(-784/32455809),(-57064/32455809),(-1328273/32455809),(-10383881/32455809),(-3631/5697),1] [false,false,false,false]]
def phaseTable : Phase.Table n where
  blocks := phaseBlocks
  labels := ![-2,0,-2,0,4,4,3,2]
  samples := ![⟨-1,.left,true⟩,⟨-1477/10000,.left,true⟩,⟨-1/10,.left,false⟩,⟨-1/100,.left,false⟩,⟨1/2,.unit,false⟩,⟨9/10,.unit,false⟩,⟨21/20,.node,false⟩,⟨2,.right,false⟩]
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row14
