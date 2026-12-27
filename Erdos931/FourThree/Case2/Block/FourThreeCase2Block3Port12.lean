module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne54 : case2RangeCheck case2BlockOk 54 1 = true :=
  case2FastBlock_one 54 (case2FastBlock_sound 54 (by decide +kernel))
#print axioms case2PortBlockOne54

theorem case2PortBlockOne55 : case2RangeCheck case2BlockOk 55 1 = true :=
  case2FastBlock_one 55 (case2FastBlock_sound 55 (by decide +kernel))
#print axioms case2PortBlockOne55

end Conjectures.Erdos.P931.FourThree
