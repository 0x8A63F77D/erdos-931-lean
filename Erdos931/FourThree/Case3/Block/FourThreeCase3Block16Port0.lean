module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne32 : case3RangeCheck case3BlockOk 32 1 = true := by decide +kernel
#print axioms case3PortBlockOne32

theorem case3PortBlockOne33 : case3RangeCheck case3BlockOk 33 1 = true := by decide +kernel
#print axioms case3PortBlockOne33

end Conjectures.Erdos.P931.FourThree
