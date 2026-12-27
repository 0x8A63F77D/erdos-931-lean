module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne9 : case2RangeCheck case2BlockOk 9 1 = true :=
  case2FastBlock_one 9 (case2FastBlock_sound 9 (by decide +kernel))
#print axioms case2PortBlockOne9

theorem case2PortBlockOne10 : case2RangeCheck case2BlockOk 10 1 = true :=
  case2FastBlock_one 10 (case2FastBlock_sound 10 (by decide +kernel))
#print axioms case2PortBlockOne10

theorem case2PortBlockOne11 : case2RangeCheck case2BlockOk 11 1 = true :=
  case2FastBlock_one 11 (case2FastBlock_sound 11 (by decide +kernel))
#print axioms case2PortBlockOne11

end Conjectures.Erdos.P931.FourThree
