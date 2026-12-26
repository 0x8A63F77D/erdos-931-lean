module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne9 : firstRangeCheck firstBlockOk 9 1 = true := by decide +kernel
#print axioms firstBlockOne9

theorem firstBlockOne10 : firstRangeCheck firstBlockOk 10 1 = true := by decide +kernel
#print axioms firstBlockOne10

theorem firstBlockOne11 : firstRangeCheck firstBlockOk 11 1 = true := by decide +kernel
#print axioms firstBlockOne11

theorem firstBlockOne12 : firstRangeCheck firstBlockOk 12 1 = true := by decide +kernel
#print axioms firstBlockOne12

theorem firstBlockOne13 : firstRangeCheck firstBlockOk 13 1 = true := by decide +kernel
#print axioms firstBlockOne13

end Conjectures.Erdos.P931.FourThree
