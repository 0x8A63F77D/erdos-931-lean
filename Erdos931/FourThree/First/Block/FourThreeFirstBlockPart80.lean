module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne80 : firstRangeCheck firstBlockOk 80 1 = true := by decide +kernel
#print axioms firstBlockOne80

theorem firstBlockOne81 : firstRangeCheck firstBlockOk 81 1 = true := by decide +kernel
#print axioms firstBlockOne81

theorem firstBlockOne82 : firstRangeCheck firstBlockOk 82 1 = true := by decide +kernel
#print axioms firstBlockOne82

theorem firstBlockOne83 : firstRangeCheck firstBlockOk 83 1 = true := by decide +kernel
#print axioms firstBlockOne83

end Conjectures.Erdos.P931.FourThree
