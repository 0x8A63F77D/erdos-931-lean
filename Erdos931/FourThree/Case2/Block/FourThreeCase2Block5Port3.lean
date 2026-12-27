module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne73 : case2RangeCheck case2BlockOk 73 1 = true :=
  case2FastBlock_one 73 (case2FastBlock_sound 73 (by decide +kernel))
#print axioms case2PortBlockOne73

theorem case2PortBlockOne74 : case2RangeCheck case2BlockOk 74 1 = true :=
  case2FastBlock_one 74 (case2FastBlock_sound 74 (by decide +kernel))
#print axioms case2PortBlockOne74

theorem case2PortBlockOne75 : case2RangeCheck case2BlockOk 75 1 = true :=
  case2FastBlock_one 75 (case2FastBlock_sound 75 (by decide +kernel))
#print axioms case2PortBlockOne75

end Conjectures.Erdos.P931.FourThree
