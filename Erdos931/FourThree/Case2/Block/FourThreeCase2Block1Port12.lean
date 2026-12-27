module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne26 : case2RangeCheck case2BlockOk 26 1 = true :=
  case2FastBlock_one 26 (case2FastBlock_sound 26 (by decide +kernel))
#print axioms case2PortBlockOne26

theorem case2PortBlockOne27 : case2RangeCheck case2BlockOk 27 1 = true :=
  case2FastBlock_one 27 (case2FastBlock_sound 27 (by decide +kernel))
#print axioms case2PortBlockOne27

end Conjectures.Erdos.P931.FourThree
