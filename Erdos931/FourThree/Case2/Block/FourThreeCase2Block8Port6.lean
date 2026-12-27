module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne118 : case2RangeCheck case2BlockOk 118 1 = true :=
  case2FastBlock_one 118 (case2FastBlock_sound 118 (by decide +kernel))
#print axioms case2PortBlockOne118

theorem case2PortBlockOne119 : case2RangeCheck case2BlockOk 119 1 = true :=
  case2FastBlock_one 119 (case2FastBlock_sound 119 (by decide +kernel))
#print axioms case2PortBlockOne119

theorem case2PortBlockOne120 : case2RangeCheck case2BlockOk 120 1 = true :=
  case2FastBlock_one 120 (case2FastBlock_sound 120 (by decide +kernel))
#print axioms case2PortBlockOne120

end Conjectures.Erdos.P931.FourThree
