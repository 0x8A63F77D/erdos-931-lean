module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne0 : case2RangeCheck case2BlockOk 0 1 = true := by decide +kernel
#print axioms case2PortBlockOne0

theorem case2PortBlockOne1 : case2RangeCheck case2BlockOk 1 1 = true := by decide +kernel
#print axioms case2PortBlockOne1

theorem case2PortBlockOne2 : case2RangeCheck case2BlockOk 2 1 = true := by decide +kernel
#print axioms case2PortBlockOne2

end Conjectures.Erdos.P931.FourThree
