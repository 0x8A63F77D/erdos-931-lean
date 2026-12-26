module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne102 : case3RangeCheck case3BlockOk 102 1 = true := by decide +kernel
#print axioms case3PortBlockOne102

theorem case3PortBlockOne103 : case3RangeCheck case3BlockOk 103 1 = true := by decide +kernel
#print axioms case3PortBlockOne103

end Conjectures.Erdos.P931.FourThree
