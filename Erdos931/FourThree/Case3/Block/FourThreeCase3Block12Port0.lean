module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne24 : case3RangeCheck case3BlockOk 24 1 = true := by decide +kernel
#print axioms case3PortBlockOne24

theorem case3PortBlockOne25 : case3RangeCheck case3BlockOk 25 1 = true := by decide +kernel
#print axioms case3PortBlockOne25

end Conjectures.Erdos.P931.FourThree
