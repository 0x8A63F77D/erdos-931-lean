module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne20 : case2RangeCheck case2BlockOk 20 1 = true := by decide +kernel
#print axioms case2PortBlockOne20

theorem case2PortBlockOne21 : case2RangeCheck case2BlockOk 21 1 = true := by decide +kernel
#print axioms case2PortBlockOne21

theorem case2PortBlockOne22 : case2RangeCheck case2BlockOk 22 1 = true := by decide +kernel
#print axioms case2PortBlockOne22

end Conjectures.Erdos.P931.FourThree
