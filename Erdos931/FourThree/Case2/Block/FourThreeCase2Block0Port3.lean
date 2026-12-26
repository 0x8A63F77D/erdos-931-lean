module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne3 : case2RangeCheck case2BlockOk 3 1 = true := by decide +kernel
#print axioms case2PortBlockOne3

theorem case2PortBlockOne4 : case2RangeCheck case2BlockOk 4 1 = true := by decide +kernel
#print axioms case2PortBlockOne4

theorem case2PortBlockOne5 : case2RangeCheck case2BlockOk 5 1 = true := by decide +kernel
#print axioms case2PortBlockOne5

end Conjectures.Erdos.P931.FourThree
