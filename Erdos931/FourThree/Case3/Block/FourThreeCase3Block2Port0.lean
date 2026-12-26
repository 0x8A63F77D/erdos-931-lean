module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne4 : case3RangeCheck case3BlockOk 4 1 = true := by decide +kernel
#print axioms case3PortBlockOne4

theorem case3PortBlockOne5 : case3RangeCheck case3BlockOk 5 1 = true := by decide +kernel
#print axioms case3PortBlockOne5

end Conjectures.Erdos.P931.FourThree
