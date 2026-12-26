module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne60 : case3RangeCheck case3BlockOk 60 1 = true := by decide +kernel
#print axioms case3PortBlockOne60

theorem case3PortBlockOne61 : case3RangeCheck case3BlockOk 61 1 = true := by decide +kernel
#print axioms case3PortBlockOne61

end Conjectures.Erdos.P931.FourThree
