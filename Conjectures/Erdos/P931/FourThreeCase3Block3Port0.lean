module
public import Conjectures.Erdos.P931.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne6 : case3RangeCheck case3BlockOk 6 1 = true := by decide +kernel
#print axioms case3PortBlockOne6

theorem case3PortBlockOne7 : case3RangeCheck case3BlockOk 7 1 = true := by decide +kernel
#print axioms case3PortBlockOne7

end Conjectures.Erdos.P931.FourThree
