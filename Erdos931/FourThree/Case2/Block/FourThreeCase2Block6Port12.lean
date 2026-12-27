module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne96 : case2RangeCheck case2BlockOk 96 1 = true :=
  case2FastBlock_one 96 (case2FastBlock_sound 96 (by decide +kernel))
#print axioms case2PortBlockOne96

theorem case2PortBlockOne97 : case2RangeCheck case2BlockOk 97 1 = true :=
  case2FastBlock_one 97 (case2FastBlock_sound 97 (by decide +kernel))
#print axioms case2PortBlockOne97

end Conjectures.Erdos.P931.FourThree
