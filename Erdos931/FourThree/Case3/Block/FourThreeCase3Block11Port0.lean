module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne22 : case3RangeCheck case3BlockOk 22 1 = true := by decide +kernel
#print axioms case3PortBlockOne22

theorem case3PortBlockOne23 : case3RangeCheck case3BlockOk 23 1 = true := by decide +kernel
#print axioms case3PortBlockOne23

end Conjectures.Erdos.P931.FourThree
