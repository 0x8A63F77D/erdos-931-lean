module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne65 : case2RangeCheck case2BlockOk 65 1 = true :=
  case2FastBlock_one 65 (case2FastBlock_sound 65 (by decide +kernel))
#print axioms case2PortBlockOne65

theorem case2PortBlockOne66 : case2RangeCheck case2BlockOk 66 1 = true :=
  case2FastBlock_one 66 (case2FastBlock_sound 66 (by decide +kernel))
#print axioms case2PortBlockOne66

theorem case2PortBlockOne67 : case2RangeCheck case2BlockOk 67 1 = true :=
  case2FastBlock_one 67 (case2FastBlock_sound 67 (by decide +kernel))
#print axioms case2PortBlockOne67

end Conjectures.Erdos.P931.FourThree
