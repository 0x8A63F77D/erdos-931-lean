module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne50 : case3RangeCheck case3BlockOk 50 1 = true := by decide +kernel
#print axioms case3PortBlockOne50

theorem case3PortBlockOne51 : case3RangeCheck case3BlockOk 51 1 = true := by decide +kernel
#print axioms case3PortBlockOne51

end Conjectures.Erdos.P931.FourThree
