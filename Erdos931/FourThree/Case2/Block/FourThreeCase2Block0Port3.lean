module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne3 : case2RangeCheck case2BlockOk 3 1 = true :=
  case2FastBlock_one 3 (case2FastBlock_sound 3 (by decide +kernel))
#print axioms case2PortBlockOne3

theorem case2PortBlockOne4 : case2RangeCheck case2BlockOk 4 1 = true :=
  case2FastBlock_one 4 (case2FastBlock_sound 4 (by decide +kernel))
#print axioms case2PortBlockOne4

theorem case2PortBlockOne5 : case2RangeCheck case2BlockOk 5 1 = true :=
  case2FastBlock_one 5 (case2FastBlock_sound 5 (by decide +kernel))
#print axioms case2PortBlockOne5

end Conjectures.Erdos.P931.FourThree
