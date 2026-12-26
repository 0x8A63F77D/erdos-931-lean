module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne14 : case3RangeCheck case3BlockOk 14 1 = true := by decide +kernel
#print axioms case3PortBlockOne14

theorem case3PortBlockOne15 : case3RangeCheck case3BlockOk 15 1 = true := by decide +kernel
#print axioms case3PortBlockOne15

end Conjectures.Erdos.P931.FourThree
