module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne5 : firstRangeCheck firstBlockOk 5 1 = true := by decide +kernel
#print axioms firstBlockOne5

theorem firstBlockOne6 : firstRangeCheck firstBlockOk 6 1 = true := by decide +kernel
#print axioms firstBlockOne6

theorem firstBlockOne7 : firstRangeCheck firstBlockOk 7 1 = true := by decide +kernel
#print axioms firstBlockOne7

theorem firstBlockOne8 : firstRangeCheck firstBlockOk 8 1 = true := by decide +kernel
#print axioms firstBlockOne8

end Conjectures.Erdos.P931.FourThree
