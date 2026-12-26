module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne40 : case2RangeCheck case2BlockOk 40 1 = true := by decide +kernel
#print axioms case2PortBlockOne40

theorem case2PortBlockOne41 : case2RangeCheck case2BlockOk 41 1 = true := by decide +kernel
#print axioms case2PortBlockOne41

end Conjectures.Erdos.P931.FourThree
