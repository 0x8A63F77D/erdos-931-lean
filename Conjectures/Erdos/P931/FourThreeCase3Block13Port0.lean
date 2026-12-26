module
public import Conjectures.Erdos.P931.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne26 : case3RangeCheck case3BlockOk 26 1 = true := by decide +kernel
#print axioms case3PortBlockOne26

theorem case3PortBlockOne27 : case3RangeCheck case3BlockOk 27 1 = true := by decide +kernel
#print axioms case3PortBlockOne27

end Conjectures.Erdos.P931.FourThree
