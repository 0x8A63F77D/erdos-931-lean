module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne12 : case3RangeCheck case3BlockOk 12 1 = true := by decide +kernel
#print axioms case3PortBlockOne12

theorem case3PortBlockOne13 : case3RangeCheck case3BlockOk 13 1 = true := by decide +kernel
#print axioms case3PortBlockOne13

end Conjectures.Erdos.P931.FourThree
