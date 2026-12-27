module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne45 : case2RangeCheck case2BlockOk 45 1 = true :=
  case2FastBlock_one 45 (case2FastBlock_sound 45 (by decide +kernel))
#print axioms case2PortBlockOne45

theorem case2PortBlockOne46 : case2RangeCheck case2BlockOk 46 1 = true :=
  case2FastBlock_one 46 (case2FastBlock_sound 46 (by decide +kernel))
#print axioms case2PortBlockOne46

theorem case2PortBlockOne47 : case2RangeCheck case2BlockOk 47 1 = true :=
  case2FastBlock_one 47 (case2FastBlock_sound 47 (by decide +kernel))
#print axioms case2PortBlockOne47

end Conjectures.Erdos.P931.FourThree
