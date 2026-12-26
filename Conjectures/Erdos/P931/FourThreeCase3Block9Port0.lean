module
public import Conjectures.Erdos.P931.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne18 : case3RangeCheck case3BlockOk 18 1 = true := by decide +kernel
#print axioms case3PortBlockOne18

theorem case3PortBlockOne19 : case3RangeCheck case3BlockOk 19 1 = true := by decide +kernel
#print axioms case3PortBlockOne19

end Conjectures.Erdos.P931.FourThree
