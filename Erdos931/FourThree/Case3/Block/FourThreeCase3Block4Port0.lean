module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne8 : case3RangeCheck case3BlockOk 8 1 = true := by decide +kernel
#print axioms case3PortBlockOne8

theorem case3PortBlockOne9 : case3RangeCheck case3BlockOk 9 1 = true := by decide +kernel
#print axioms case3PortBlockOne9

end Conjectures.Erdos.P931.FourThree
