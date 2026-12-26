module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne19 : firstRangeCheck firstBlockOk 19 1 = true := by decide +kernel
#print axioms firstBlockOne19

theorem firstBlockOne20 : firstRangeCheck firstBlockOk 20 1 = true := by decide +kernel
#print axioms firstBlockOne20

theorem firstBlockOne21 : firstRangeCheck firstBlockOk 21 1 = true := by decide +kernel
#print axioms firstBlockOne21

theorem firstBlockOne22 : firstRangeCheck firstBlockOk 22 1 = true := by decide +kernel
#print axioms firstBlockOne22

theorem firstBlockOne23 : firstRangeCheck firstBlockOk 23 1 = true := by decide +kernel
#print axioms firstBlockOne23

end Conjectures.Erdos.P931.FourThree
