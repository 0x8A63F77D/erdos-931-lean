module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne6 : case2RangeCheck case2BlockOk 6 1 = true := by decide +kernel
#print axioms case2PortBlockOne6

theorem case2PortBlockOne7 : case2RangeCheck case2BlockOk 7 1 = true := by decide +kernel
#print axioms case2PortBlockOne7

theorem case2PortBlockOne8 : case2RangeCheck case2BlockOk 8 1 = true := by decide +kernel
#print axioms case2PortBlockOne8

end Conjectures.Erdos.P931.FourThree
