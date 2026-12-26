module
public import Conjectures.Erdos.P931.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne84 : case3RangeCheck case3BlockOk 84 1 = true := by decide +kernel
#print axioms case3PortBlockOne84

theorem case3PortBlockOne85 : case3RangeCheck case3BlockOk 85 1 = true := by decide +kernel
#print axioms case3PortBlockOne85

end Conjectures.Erdos.P931.FourThree
