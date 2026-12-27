module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne51 : case2RangeCheck case2BlockOk 51 1 = true :=
  case2FastBlock_one 51 (case2FastBlock_sound 51 (by decide +kernel))
#print axioms case2PortBlockOne51

theorem case2PortBlockOne52 : case2RangeCheck case2BlockOk 52 1 = true :=
  case2FastBlock_one 52 (case2FastBlock_sound 52 (by decide +kernel))
#print axioms case2PortBlockOne52

theorem case2PortBlockOne53 : case2RangeCheck case2BlockOk 53 1 = true :=
  case2FastBlock_one 53 (case2FastBlock_sound 53 (by decide +kernel))
#print axioms case2PortBlockOne53

end Conjectures.Erdos.P931.FourThree
