module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne86 : case3RangeCheck case3BlockOk 86 1 = true := by decide +kernel
#print axioms case3PortBlockOne86

theorem case3PortBlockOne87 : case3RangeCheck case3BlockOk 87 1 = true := by decide +kernel
#print axioms case3PortBlockOne87

end Conjectures.Erdos.P931.FourThree
