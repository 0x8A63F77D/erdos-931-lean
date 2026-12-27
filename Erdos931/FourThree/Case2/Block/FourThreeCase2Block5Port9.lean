module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne79 : case2RangeCheck case2BlockOk 79 1 = true :=
  case2FastBlock_one 79 (case2FastBlock_sound 79 (by decide +kernel))
#print axioms case2PortBlockOne79

theorem case2PortBlockOne80 : case2RangeCheck case2BlockOk 80 1 = true :=
  case2FastBlock_one 80 (case2FastBlock_sound 80 (by decide +kernel))
#print axioms case2PortBlockOne80

theorem case2PortBlockOne81 : case2RangeCheck case2BlockOk 81 1 = true :=
  case2FastBlock_one 81 (case2FastBlock_sound 81 (by decide +kernel))
#print axioms case2PortBlockOne81

end Conjectures.Erdos.P931.FourThree
