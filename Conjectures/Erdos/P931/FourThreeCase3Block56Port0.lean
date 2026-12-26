module
public import Conjectures.Erdos.P931.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne112 : case3RangeCheck case3BlockOk 112 1 = true := by decide +kernel
#print axioms case3PortBlockOne112

theorem case3PortBlockOne113 : case3RangeCheck case3BlockOk 113 1 = true := by decide +kernel
#print axioms case3PortBlockOne113

end Conjectures.Erdos.P931.FourThree
