module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne120 : case3RangeCheck case3BlockOk 120 1 = true := by decide +kernel
#print axioms case3PortBlockOne120

theorem case3PortBlockOne121 : case3RangeCheck case3BlockOk 121 1 = true := by decide +kernel
#print axioms case3PortBlockOne121

end Conjectures.Erdos.P931.FourThree
