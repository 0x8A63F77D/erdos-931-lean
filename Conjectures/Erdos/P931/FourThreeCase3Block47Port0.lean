module
public import Conjectures.Erdos.P931.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne94 : case3RangeCheck case3BlockOk 94 1 = true := by decide +kernel
#print axioms case3PortBlockOne94

theorem case3PortBlockOne95 : case3RangeCheck case3BlockOk 95 1 = true := by decide +kernel
#print axioms case3PortBlockOne95

end Conjectures.Erdos.P931.FourThree
