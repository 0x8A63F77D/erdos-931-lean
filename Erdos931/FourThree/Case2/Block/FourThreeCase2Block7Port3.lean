module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne101 : case2RangeCheck case2BlockOk 101 1 = true :=
  case2FastBlock_one 101 (case2FastBlock_sound 101 (by decide +kernel))
#print axioms case2PortBlockOne101

theorem case2PortBlockOne102 : case2RangeCheck case2BlockOk 102 1 = true :=
  case2FastBlock_one 102 (case2FastBlock_sound 102 (by decide +kernel))
#print axioms case2PortBlockOne102

theorem case2PortBlockOne103 : case2RangeCheck case2BlockOk 103 1 = true :=
  case2FastBlock_one 103 (case2FastBlock_sound 103 (by decide +kernel))
#print axioms case2PortBlockOne103

end Conjectures.Erdos.P931.FourThree
