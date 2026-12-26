module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne128 : case3RangeCheck case3BlockOk 128 1 = true := by decide +kernel
#print axioms case3PortBlockOne128

theorem case3PortBlockOne129 : case3RangeCheck case3BlockOk 129 1 = true := by decide +kernel
#print axioms case3PortBlockOne129

end Conjectures.Erdos.P931.FourThree
