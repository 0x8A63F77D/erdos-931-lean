module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne14 : firstRangeCheck firstBlockOk 14 1 = true := by decide +kernel
#print axioms firstBlockOne14

theorem firstBlockOne15 : firstRangeCheck firstBlockOk 15 1 = true := by decide +kernel
#print axioms firstBlockOne15

theorem firstBlockOne16 : firstRangeCheck firstBlockOk 16 1 = true := by decide +kernel
#print axioms firstBlockOne16

theorem firstBlockOne17 : firstRangeCheck firstBlockOk 17 1 = true := by decide +kernel
#print axioms firstBlockOne17

theorem firstBlockOne18 : firstRangeCheck firstBlockOk 18 1 = true := by decide +kernel
#print axioms firstBlockOne18

end Conjectures.Erdos.P931.FourThree
