module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne12 : case2RangeCheck case2BlockOk 12 1 = true := by decide +kernel
#print axioms case2PortBlockOne12

theorem case2PortBlockOne13 : case2RangeCheck case2BlockOk 13 1 = true := by decide +kernel
#print axioms case2PortBlockOne13

end Conjectures.Erdos.P931.FourThree
