module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne104 : case3RangeCheck case3BlockOk 104 1 = true := by decide +kernel
#print axioms case3PortBlockOne104

theorem case3PortBlockOne105 : case3RangeCheck case3BlockOk 105 1 = true := by decide +kernel
#print axioms case3PortBlockOne105

end Conjectures.Erdos.P931.FourThree
