module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne124 : case3RangeCheck case3BlockOk 124 1 = true := by decide +kernel
#print axioms case3PortBlockOne124

theorem case3PortBlockOne125 : case3RangeCheck case3BlockOk 125 1 = true := by decide +kernel
#print axioms case3PortBlockOne125

end Conjectures.Erdos.P931.FourThree
