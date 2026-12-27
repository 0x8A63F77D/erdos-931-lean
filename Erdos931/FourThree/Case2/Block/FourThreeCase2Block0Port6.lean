module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne6 : case2RangeCheck case2BlockOk 6 1 = true :=
  case2FastBlock_one 6 (case2FastBlock_sound 6 (by decide +kernel))
#print axioms case2PortBlockOne6

theorem case2PortBlockOne7 : case2RangeCheck case2BlockOk 7 1 = true :=
  case2FastBlock_one 7 (case2FastBlock_sound 7 (by decide +kernel))
#print axioms case2PortBlockOne7

theorem case2PortBlockOne8 : case2RangeCheck case2BlockOk 8 1 = true :=
  case2FastBlock_one 8 (case2FastBlock_sound 8 (by decide +kernel))
#print axioms case2PortBlockOne8

end Conjectures.Erdos.P931.FourThree
