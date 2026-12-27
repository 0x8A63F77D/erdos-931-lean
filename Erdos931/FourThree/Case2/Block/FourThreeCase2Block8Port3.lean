module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne115 : case2RangeCheck case2BlockOk 115 1 = true :=
  case2FastBlock_one 115 (case2FastBlock_sound 115 (by decide +kernel))
#print axioms case2PortBlockOne115

theorem case2PortBlockOne116 : case2RangeCheck case2BlockOk 116 1 = true :=
  case2FastBlock_one 116 (case2FastBlock_sound 116 (by decide +kernel))
#print axioms case2PortBlockOne116

theorem case2PortBlockOne117 : case2RangeCheck case2BlockOk 117 1 = true :=
  case2FastBlock_one 117 (case2FastBlock_sound 117 (by decide +kernel))
#print axioms case2PortBlockOne117

end Conjectures.Erdos.P931.FourThree
