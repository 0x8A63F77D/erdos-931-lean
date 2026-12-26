module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne1 : firstRangeCheck firstBlockOk 1 1 = true := by decide +kernel
#print axioms firstBlockOne1

theorem firstBlockOne2 : firstRangeCheck firstBlockOk 2 1 = true := by decide +kernel
#print axioms firstBlockOne2

theorem firstBlockOne3 : firstRangeCheck firstBlockOk 3 1 = true := by decide +kernel
#print axioms firstBlockOne3

theorem firstBlockOne4 : firstRangeCheck firstBlockOk 4 1 = true := by decide +kernel
#print axioms firstBlockOne4

end Conjectures.Erdos.P931.FourThree
