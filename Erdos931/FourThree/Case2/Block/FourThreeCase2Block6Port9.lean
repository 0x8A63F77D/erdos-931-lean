module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne93 : case2RangeCheck case2BlockOk 93 1 = true :=
  case2FastBlock_one 93 (case2FastBlock_sound 93 (by decide +kernel))
#print axioms case2PortBlockOne93

theorem case2PortBlockOne94 : case2RangeCheck case2BlockOk 94 1 = true :=
  case2FastBlock_one 94 (case2FastBlock_sound 94 (by decide +kernel))
#print axioms case2PortBlockOne94

theorem case2PortBlockOne95 : case2RangeCheck case2BlockOk 95 1 = true :=
  case2FastBlock_one 95 (case2FastBlock_sound 95 (by decide +kernel))
#print axioms case2PortBlockOne95

end Conjectures.Erdos.P931.FourThree
