module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne31 : case2RangeCheck case2BlockOk 31 1 = true :=
  case2FastBlock_one 31 (case2FastBlock_sound 31 (by decide +kernel))
#print axioms case2PortBlockOne31

theorem case2PortBlockOne32 : case2RangeCheck case2BlockOk 32 1 = true :=
  case2FastBlock_one 32 (case2FastBlock_sound 32 (by decide +kernel))
#print axioms case2PortBlockOne32

theorem case2PortBlockOne33 : case2RangeCheck case2BlockOk 33 1 = true :=
  case2FastBlock_one 33 (case2FastBlock_sound 33 (by decide +kernel))
#print axioms case2PortBlockOne33

end Conjectures.Erdos.P931.FourThree
