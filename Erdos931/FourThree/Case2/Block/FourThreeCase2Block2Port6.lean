module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne34 : case2RangeCheck case2BlockOk 34 1 = true :=
  case2FastBlock_one 34 (case2FastBlock_sound 34 (by decide +kernel))
#print axioms case2PortBlockOne34

theorem case2PortBlockOne35 : case2RangeCheck case2BlockOk 35 1 = true :=
  case2FastBlock_one 35 (case2FastBlock_sound 35 (by decide +kernel))
#print axioms case2PortBlockOne35

theorem case2PortBlockOne36 : case2RangeCheck case2BlockOk 36 1 = true :=
  case2FastBlock_one 36 (case2FastBlock_sound 36 (by decide +kernel))
#print axioms case2PortBlockOne36

end Conjectures.Erdos.P931.FourThree
