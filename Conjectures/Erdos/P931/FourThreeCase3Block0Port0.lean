module
public import Conjectures.Erdos.P931.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne0 : case3RangeCheck case3BlockOk 0 1 = true := by decide +kernel
#print axioms case3PortBlockOne0

theorem case3PortBlockOne1 : case3RangeCheck case3BlockOk 1 1 = true := by decide +kernel
#print axioms case3PortBlockOne1

end Conjectures.Erdos.P931.FourThree
