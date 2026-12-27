module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne37 : case2RangeCheck case2BlockOk 37 1 = true :=
  case2FastBlock_one 37 (case2FastBlock_sound 37 (by decide +kernel))
#print axioms case2PortBlockOne37

theorem case2PortBlockOne38 : case2RangeCheck case2BlockOk 38 1 = true :=
  case2FastBlock_one 38 (case2FastBlock_sound 38 (by decide +kernel))
#print axioms case2PortBlockOne38

theorem case2PortBlockOne39 : case2RangeCheck case2BlockOk 39 1 = true :=
  case2FastBlock_one 39 (case2FastBlock_sound 39 (by decide +kernel))
#print axioms case2PortBlockOne39

end Conjectures.Erdos.P931.FourThree
