module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne92 : case3RangeCheck case3BlockOk 92 1 = true := by decide +kernel
#print axioms case3PortBlockOne92

theorem case3PortBlockOne93 : case3RangeCheck case3BlockOk 93 1 = true := by decide +kernel
#print axioms case3PortBlockOne93

end Conjectures.Erdos.P931.FourThree
