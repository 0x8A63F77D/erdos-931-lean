module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne110 : case3RangeCheck case3BlockOk 110 1 = true := by decide +kernel
#print axioms case3PortBlockOne110

theorem case3PortBlockOne111 : case3RangeCheck case3BlockOk 111 1 = true := by decide +kernel
#print axioms case3PortBlockOne111

end Conjectures.Erdos.P931.FourThree
