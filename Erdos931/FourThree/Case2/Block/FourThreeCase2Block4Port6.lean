module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne62 : case2RangeCheck case2BlockOk 62 1 = true :=
  case2FastBlock_one 62 (case2FastBlock_sound 62 (by decide +kernel))
#print axioms case2PortBlockOne62

theorem case2PortBlockOne63 : case2RangeCheck case2BlockOk 63 1 = true :=
  case2FastBlock_one 63 (case2FastBlock_sound 63 (by decide +kernel))
#print axioms case2PortBlockOne63

theorem case2PortBlockOne64 : case2RangeCheck case2BlockOk 64 1 = true :=
  case2FastBlock_one 64 (case2FastBlock_sound 64 (by decide +kernel))
#print axioms case2PortBlockOne64

end Conjectures.Erdos.P931.FourThree
