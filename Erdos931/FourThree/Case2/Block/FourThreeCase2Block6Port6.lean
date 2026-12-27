module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne90 : case2RangeCheck case2BlockOk 90 1 = true :=
  case2FastBlock_one 90 (case2FastBlock_sound 90 (by decide +kernel))
#print axioms case2PortBlockOne90

theorem case2PortBlockOne91 : case2RangeCheck case2BlockOk 91 1 = true :=
  case2FastBlock_one 91 (case2FastBlock_sound 91 (by decide +kernel))
#print axioms case2PortBlockOne91

theorem case2PortBlockOne92 : case2RangeCheck case2BlockOk 92 1 = true :=
  case2FastBlock_one 92 (case2FastBlock_sound 92 (by decide +kernel))
#print axioms case2PortBlockOne92

end Conjectures.Erdos.P931.FourThree
