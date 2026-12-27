module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne121 : case2RangeCheck case2BlockOk 121 1 = true :=
  case2FastBlock_one 121 (case2FastBlock_sound 121 (by decide +kernel))
#print axioms case2PortBlockOne121

theorem case2PortBlockOne122 : case2RangeCheck case2BlockOk 122 1 = true :=
  case2FastBlock_one 122 (case2FastBlock_sound 122 (by decide +kernel))
#print axioms case2PortBlockOne122

theorem case2PortBlockOne123 : case2RangeCheck case2BlockOk 123 1 = true :=
  case2FastBlock_one 123 (case2FastBlock_sound 123 (by decide +kernel))
#print axioms case2PortBlockOne123

end Conjectures.Erdos.P931.FourThree
