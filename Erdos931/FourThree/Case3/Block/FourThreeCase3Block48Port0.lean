module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne96 : case3RangeCheck case3BlockOk 96 1 = true := by decide +kernel
#print axioms case3PortBlockOne96

theorem case3PortBlockOne97 : case3RangeCheck case3BlockOk 97 1 = true := by decide +kernel
#print axioms case3PortBlockOne97

end Conjectures.Erdos.P931.FourThree
