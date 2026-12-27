module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne48 : case2RangeCheck case2BlockOk 48 1 = true :=
  case2FastBlock_one 48 (case2FastBlock_sound 48 (by decide +kernel))
#print axioms case2PortBlockOne48

theorem case2PortBlockOne49 : case2RangeCheck case2BlockOk 49 1 = true :=
  case2FastBlock_one 49 (case2FastBlock_sound 49 (by decide +kernel))
#print axioms case2PortBlockOne49

theorem case2PortBlockOne50 : case2RangeCheck case2BlockOk 50 1 = true :=
  case2FastBlock_one 50 (case2FastBlock_sound 50 (by decide +kernel))
#print axioms case2PortBlockOne50

end Conjectures.Erdos.P931.FourThree
