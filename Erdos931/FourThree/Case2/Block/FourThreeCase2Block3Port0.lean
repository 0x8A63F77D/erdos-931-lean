module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne42 : case2RangeCheck case2BlockOk 42 1 = true := by decide +kernel
#print axioms case2PortBlockOne42

theorem case2PortBlockOne43 : case2RangeCheck case2BlockOk 43 1 = true := by decide +kernel
#print axioms case2PortBlockOne43

theorem case2PortBlockOne44 : case2RangeCheck case2BlockOk 44 1 = true := by decide +kernel
#print axioms case2PortBlockOne44

end Conjectures.Erdos.P931.FourThree
