module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne20 : case3RangeCheck case3BlockOk 20 1 = true := by decide +kernel
#print axioms case3PortBlockOne20

theorem case3PortBlockOne21 : case3RangeCheck case3BlockOk 21 1 = true := by decide +kernel
#print axioms case3PortBlockOne21

end Conjectures.Erdos.P931.FourThree
