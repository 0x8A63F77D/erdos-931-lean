module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne68 : case2RangeCheck case2BlockOk 68 1 = true :=
  case2FastBlock_one 68 (case2FastBlock_sound 68 (by decide +kernel))
#print axioms case2PortBlockOne68

theorem case2PortBlockOne69 : case2RangeCheck case2BlockOk 69 1 = true :=
  case2FastBlock_one 69 (case2FastBlock_sound 69 (by decide +kernel))
#print axioms case2PortBlockOne69

end Conjectures.Erdos.P931.FourThree
