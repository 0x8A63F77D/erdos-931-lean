module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne66 : firstRangeCheck firstBlockOk 66 1 = true := by decide +kernel
#print axioms firstBlockOne66

theorem firstBlockOne67 : firstRangeCheck firstBlockOk 67 1 = true := by decide +kernel
#print axioms firstBlockOne67

theorem firstBlockOne68 : firstRangeCheck firstBlockOk 68 1 = true := by decide +kernel
#print axioms firstBlockOne68

theorem firstBlockOne69 : firstRangeCheck firstBlockOk 69 1 = true := by decide +kernel
#print axioms firstBlockOne69

end Conjectures.Erdos.P931.FourThree
