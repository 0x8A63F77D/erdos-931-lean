module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne82 : case2RangeCheck case2BlockOk 82 1 = true :=
  case2FastBlock_one 82 (case2FastBlock_sound 82 (by decide +kernel))
#print axioms case2PortBlockOne82

theorem case2PortBlockOne83 : case2RangeCheck case2BlockOk 83 1 = true :=
  case2FastBlock_one 83 (case2FastBlock_sound 83 (by decide +kernel))
#print axioms case2PortBlockOne83

end Conjectures.Erdos.P931.FourThree
