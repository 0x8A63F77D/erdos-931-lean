module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne107 : case2RangeCheck case2BlockOk 107 1 = true :=
  case2FastBlock_one 107 (case2FastBlock_sound 107 (by decide +kernel))
#print axioms case2PortBlockOne107

theorem case2PortBlockOne108 : case2RangeCheck case2BlockOk 108 1 = true :=
  case2FastBlock_one 108 (case2FastBlock_sound 108 (by decide +kernel))
#print axioms case2PortBlockOne108

theorem case2PortBlockOne109 : case2RangeCheck case2BlockOk 109 1 = true :=
  case2FastBlock_one 109 (case2FastBlock_sound 109 (by decide +kernel))
#print axioms case2PortBlockOne109

end Conjectures.Erdos.P931.FourThree
