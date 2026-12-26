module
public import Conjectures.Erdos.P931.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne30 : case3RangeCheck case3BlockOk 30 1 = true := by decide +kernel
#print axioms case3PortBlockOne30

theorem case3PortBlockOne31 : case3RangeCheck case3BlockOk 31 1 = true := by decide +kernel
#print axioms case3PortBlockOne31

end Conjectures.Erdos.P931.FourThree
