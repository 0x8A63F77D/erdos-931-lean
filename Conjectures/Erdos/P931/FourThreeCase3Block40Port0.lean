module
public import Conjectures.Erdos.P931.FourThreeCase3BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBlockOne80 : case3RangeCheck case3BlockOk 80 1 = true := by decide +kernel
#print axioms case3PortBlockOne80

theorem case3PortBlockOne81 : case3RangeCheck case3BlockOk 81 1 = true := by decide +kernel
#print axioms case3PortBlockOne81

end Conjectures.Erdos.P931.FourThree
