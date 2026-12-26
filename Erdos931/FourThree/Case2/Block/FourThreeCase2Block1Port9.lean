module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne23 : case2RangeCheck case2BlockOk 23 1 = true := by decide +kernel
#print axioms case2PortBlockOne23

theorem case2PortBlockOne24 : case2RangeCheck case2BlockOk 24 1 = true := by decide +kernel
#print axioms case2PortBlockOne24

theorem case2PortBlockOne25 : case2RangeCheck case2BlockOk 25 1 = true := by decide +kernel
#print axioms case2PortBlockOne25

end Conjectures.Erdos.P931.FourThree
