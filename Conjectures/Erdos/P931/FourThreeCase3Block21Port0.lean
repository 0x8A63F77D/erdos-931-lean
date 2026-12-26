module
public import Conjectures.Erdos.P931.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne42 : case3RangeCheck case3BlockOk 42 1 = true := by decide +kernel
#print axioms case3PortBlockOne42

theorem case3PortBlockOne43 : case3RangeCheck case3BlockOk 43 1 = true := by decide +kernel
#print axioms case3PortBlockOne43

end Conjectures.Erdos.P931.FourThree
