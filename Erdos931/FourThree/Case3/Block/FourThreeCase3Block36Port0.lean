module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne72 : case3RangeCheck case3BlockOk 72 1 = true := by decide +kernel
#print axioms case3PortBlockOne72

theorem case3PortBlockOne73 : case3RangeCheck case3BlockOk 73 1 = true := by decide +kernel
#print axioms case3PortBlockOne73

end Conjectures.Erdos.P931.FourThree
