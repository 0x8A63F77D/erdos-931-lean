module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne87 : case2RangeCheck case2BlockOk 87 1 = true :=
  case2FastBlock_one 87 (case2FastBlock_sound 87 (by decide +kernel))
#print axioms case2PortBlockOne87

theorem case2PortBlockOne88 : case2RangeCheck case2BlockOk 88 1 = true :=
  case2FastBlock_one 88 (case2FastBlock_sound 88 (by decide +kernel))
#print axioms case2PortBlockOne88

theorem case2PortBlockOne89 : case2RangeCheck case2BlockOk 89 1 = true :=
  case2FastBlock_one 89 (case2FastBlock_sound 89 (by decide +kernel))
#print axioms case2PortBlockOne89

end Conjectures.Erdos.P931.FourThree
