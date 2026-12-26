module
public import Conjectures.Erdos.P931.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne2 : case3RangeCheck case3BlockOk 2 1 = true := by decide +kernel
#print axioms case3PortBlockOne2

theorem case3PortBlockOne3 : case3RangeCheck case3BlockOk 3 1 = true := by decide +kernel
#print axioms case3PortBlockOne3

end Conjectures.Erdos.P931.FourThree
