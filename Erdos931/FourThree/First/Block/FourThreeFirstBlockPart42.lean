module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne42 : firstRangeCheck firstBlockOk 42 1 = true := by decide +kernel
#print axioms firstBlockOne42

theorem firstBlockOne43 : firstRangeCheck firstBlockOk 43 1 = true := by decide +kernel
#print axioms firstBlockOne43

theorem firstBlockOne44 : firstRangeCheck firstBlockOk 44 1 = true := by decide +kernel
#print axioms firstBlockOne44

theorem firstBlockOne45 : firstRangeCheck firstBlockOk 45 1 = true := by decide +kernel
#print axioms firstBlockOne45

theorem firstBlockOne46 : firstRangeCheck firstBlockOk 46 1 = true := by decide +kernel
#print axioms firstBlockOne46

end Conjectures.Erdos.P931.FourThree
