module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne10 : case3RangeCheck case3BlockOk 10 1 = true := by decide +kernel
#print axioms case3PortBlockOne10

theorem case3PortBlockOne11 : case3RangeCheck case3BlockOk 11 1 = true := by decide +kernel
#print axioms case3PortBlockOne11

end Conjectures.Erdos.P931.FourThree
