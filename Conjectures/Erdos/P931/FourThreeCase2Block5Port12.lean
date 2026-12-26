module
public import Conjectures.Erdos.P931.FourThreeCase2BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBlockOne82 : case2RangeCheck case2BlockOk 82 1 = true := by decide +kernel
#print axioms case2PortBlockOne82

theorem case2PortBlockOne83 : case2RangeCheck case2BlockOk 83 1 = true := by decide +kernel
#print axioms case2PortBlockOne83

end Conjectures.Erdos.P931.FourThree
