module
public import Conjectures.Erdos.P931.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne62 : case3RangeCheck case3BlockOk 62 1 = true := by decide +kernel
#print axioms case3PortBlockOne62

theorem case3PortBlockOne63 : case3RangeCheck case3BlockOk 63 1 = true := by decide +kernel
#print axioms case3PortBlockOne63

end Conjectures.Erdos.P931.FourThree
