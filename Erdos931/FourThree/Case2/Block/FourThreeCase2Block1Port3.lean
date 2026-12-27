module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne17 : case2RangeCheck case2BlockOk 17 1 = true :=
  case2FastBlock_one 17 (case2FastBlock_sound 17 (by decide +kernel))
#print axioms case2PortBlockOne17

theorem case2PortBlockOne18 : case2RangeCheck case2BlockOk 18 1 = true :=
  case2FastBlock_one 18 (case2FastBlock_sound 18 (by decide +kernel))
#print axioms case2PortBlockOne18

theorem case2PortBlockOne19 : case2RangeCheck case2BlockOk 19 1 = true :=
  case2FastBlock_one 19 (case2FastBlock_sound 19 (by decide +kernel))
#print axioms case2PortBlockOne19

end Conjectures.Erdos.P931.FourThree
