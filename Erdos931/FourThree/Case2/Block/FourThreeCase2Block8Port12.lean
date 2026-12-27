module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne124 : case2RangeCheck case2BlockOk 124 1 = true :=
  case2FastBlock_one 124 (case2FastBlock_sound 124 (by decide +kernel))
#print axioms case2PortBlockOne124

theorem case2PortBlockOne125 : case2RangeCheck case2BlockOk 125 1 = true :=
  case2FastBlock_one 125 (case2FastBlock_sound 125 (by decide +kernel))
#print axioms case2PortBlockOne125

end Conjectures.Erdos.P931.FourThree
