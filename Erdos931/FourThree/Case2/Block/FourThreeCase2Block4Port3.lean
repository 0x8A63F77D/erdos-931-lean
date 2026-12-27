module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne59 : case2RangeCheck case2BlockOk 59 1 = true :=
  case2FastBlock_one 59 (case2FastBlock_sound 59 (by decide +kernel))
#print axioms case2PortBlockOne59

theorem case2PortBlockOne60 : case2RangeCheck case2BlockOk 60 1 = true :=
  case2FastBlock_one 60 (case2FastBlock_sound 60 (by decide +kernel))
#print axioms case2PortBlockOne60

theorem case2PortBlockOne61 : case2RangeCheck case2BlockOk 61 1 = true :=
  case2FastBlock_one 61 (case2FastBlock_sound 61 (by decide +kernel))
#print axioms case2PortBlockOne61

end Conjectures.Erdos.P931.FourThree
