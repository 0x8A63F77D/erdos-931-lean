module
public import Conjectures.Erdos.P931.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne40 : case3RangeCheck case3BlockOk 40 1 = true := by decide +kernel
#print axioms case3PortBlockOne40

theorem case3PortBlockOne41 : case3RangeCheck case3BlockOk 41 1 = true := by decide +kernel
#print axioms case3PortBlockOne41

end Conjectures.Erdos.P931.FourThree
