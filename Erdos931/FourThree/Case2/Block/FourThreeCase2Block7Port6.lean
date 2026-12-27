module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne104 : case2RangeCheck case2BlockOk 104 1 = true :=
  case2FastBlock_one 104 (case2FastBlock_sound 104 (by decide +kernel))
#print axioms case2PortBlockOne104

theorem case2PortBlockOne105 : case2RangeCheck case2BlockOk 105 1 = true :=
  case2FastBlock_one 105 (case2FastBlock_sound 105 (by decide +kernel))
#print axioms case2PortBlockOne105

theorem case2PortBlockOne106 : case2RangeCheck case2BlockOk 106 1 = true :=
  case2FastBlock_one 106 (case2FastBlock_sound 106 (by decide +kernel))
#print axioms case2PortBlockOne106

end Conjectures.Erdos.P931.FourThree
