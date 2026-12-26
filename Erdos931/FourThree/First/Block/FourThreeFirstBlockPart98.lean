module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne98 : firstRangeCheck firstBlockOk 98 1 = true := by decide +kernel
#print axioms firstBlockOne98

theorem firstBlockOne99 : firstRangeCheck firstBlockOk 99 1 = true := by decide +kernel
#print axioms firstBlockOne99

theorem firstBlockOne100 : firstRangeCheck firstBlockOk 100 1 = true := by decide +kernel
#print axioms firstBlockOne100

theorem firstBlockOne101 : firstRangeCheck firstBlockOk 101 1 = true := by decide +kernel
#print axioms firstBlockOne101

theorem firstBlockOne102 : firstRangeCheck firstBlockOk 102 1 = true := by decide +kernel
#print axioms firstBlockOne102

end Conjectures.Erdos.P931.FourThree
