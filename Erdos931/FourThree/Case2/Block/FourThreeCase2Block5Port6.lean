module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne76 : case2RangeCheck case2BlockOk 76 1 = true :=
  case2FastBlock_one 76 (case2FastBlock_sound 76 (by decide +kernel))
#print axioms case2PortBlockOne76

theorem case2PortBlockOne77 : case2RangeCheck case2BlockOk 77 1 = true :=
  case2FastBlock_one 77 (case2FastBlock_sound 77 (by decide +kernel))
#print axioms case2PortBlockOne77

theorem case2PortBlockOne78 : case2RangeCheck case2BlockOk 78 1 = true :=
  case2FastBlock_one 78 (case2FastBlock_sound 78 (by decide +kernel))
#print axioms case2PortBlockOne78

end Conjectures.Erdos.P931.FourThree
