module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne100 : case3RangeCheck case3BlockOk 100 1 = true := by decide +kernel
#print axioms case3PortBlockOne100

theorem case3PortBlockOne101 : case3RangeCheck case3BlockOk 101 1 = true := by decide +kernel
#print axioms case3PortBlockOne101

end Conjectures.Erdos.P931.FourThree
