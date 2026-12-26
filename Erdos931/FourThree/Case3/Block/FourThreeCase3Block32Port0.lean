module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne64 : case3RangeCheck case3BlockOk 64 1 = true := by decide +kernel
#print axioms case3PortBlockOne64

theorem case3PortBlockOne65 : case3RangeCheck case3BlockOk 65 1 = true := by decide +kernel
#print axioms case3PortBlockOne65

end Conjectures.Erdos.P931.FourThree
