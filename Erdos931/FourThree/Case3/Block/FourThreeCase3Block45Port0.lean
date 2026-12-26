module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne90 : case3RangeCheck case3BlockOk 90 1 = true := by decide +kernel
#print axioms case3PortBlockOne90

theorem case3PortBlockOne91 : case3RangeCheck case3BlockOk 91 1 = true := by decide +kernel
#print axioms case3PortBlockOne91

end Conjectures.Erdos.P931.FourThree
