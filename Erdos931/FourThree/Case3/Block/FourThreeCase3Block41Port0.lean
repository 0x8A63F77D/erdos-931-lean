module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne82 : case3RangeCheck case3BlockOk 82 1 = true := by decide +kernel
#print axioms case3PortBlockOne82

theorem case3PortBlockOne83 : case3RangeCheck case3BlockOk 83 1 = true := by decide +kernel
#print axioms case3PortBlockOne83

end Conjectures.Erdos.P931.FourThree
