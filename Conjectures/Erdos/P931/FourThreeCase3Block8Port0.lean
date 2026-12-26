module
public import Conjectures.Erdos.P931.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne16 : case3RangeCheck case3BlockOk 16 1 = true := by decide +kernel
#print axioms case3PortBlockOne16

theorem case3PortBlockOne17 : case3RangeCheck case3BlockOk 17 1 = true := by decide +kernel
#print axioms case3PortBlockOne17

end Conjectures.Erdos.P931.FourThree
