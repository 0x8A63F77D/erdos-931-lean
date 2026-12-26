module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne98 : case3RangeCheck case3BlockOk 98 1 = true := by decide +kernel
#print axioms case3PortBlockOne98

theorem case3PortBlockOne99 : case3RangeCheck case3BlockOk 99 1 = true := by decide +kernel
#print axioms case3PortBlockOne99

end Conjectures.Erdos.P931.FourThree
