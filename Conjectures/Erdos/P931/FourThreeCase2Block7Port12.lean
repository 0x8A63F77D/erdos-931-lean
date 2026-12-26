module
public import Conjectures.Erdos.P931.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne110 : case2RangeCheck case2BlockOk 110 1 = true := by decide +kernel
#print axioms case2PortBlockOne110

theorem case2PortBlockOne111 : case2RangeCheck case2BlockOk 111 1 = true := by decide +kernel
#print axioms case2PortBlockOne111

end Conjectures.Erdos.P931.FourThree
