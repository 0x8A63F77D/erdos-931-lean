module
public import Conjectures.Erdos.P931.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne52 : case3RangeCheck case3BlockOk 52 1 = true := by decide +kernel
#print axioms case3PortBlockOne52

theorem case3PortBlockOne53 : case3RangeCheck case3BlockOk 53 1 = true := by decide +kernel
#print axioms case3PortBlockOne53

end Conjectures.Erdos.P931.FourThree
