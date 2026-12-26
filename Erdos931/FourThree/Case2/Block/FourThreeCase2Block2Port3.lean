module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne31 : case2RangeCheck case2BlockOk 31 1 = true := by decide +kernel
#print axioms case2PortBlockOne31

theorem case2PortBlockOne32 : case2RangeCheck case2BlockOk 32 1 = true := by decide +kernel
#print axioms case2PortBlockOne32

theorem case2PortBlockOne33 : case2RangeCheck case2BlockOk 33 1 = true := by decide +kernel
#print axioms case2PortBlockOne33

end Conjectures.Erdos.P931.FourThree
