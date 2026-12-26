module
public import Conjectures.Erdos.P931.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne44 : case3RangeCheck case3BlockOk 44 1 = true := by decide +kernel
#print axioms case3PortBlockOne44

theorem case3PortBlockOne45 : case3RangeCheck case3BlockOk 45 1 = true := by decide +kernel
#print axioms case3PortBlockOne45

end Conjectures.Erdos.P931.FourThree
