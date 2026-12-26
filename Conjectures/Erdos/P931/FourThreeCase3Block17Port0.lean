module
public import Conjectures.Erdos.P931.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne34 : case3RangeCheck case3BlockOk 34 1 = true := by decide +kernel
#print axioms case3PortBlockOne34

theorem case3PortBlockOne35 : case3RangeCheck case3BlockOk 35 1 = true := by decide +kernel
#print axioms case3PortBlockOne35

end Conjectures.Erdos.P931.FourThree
