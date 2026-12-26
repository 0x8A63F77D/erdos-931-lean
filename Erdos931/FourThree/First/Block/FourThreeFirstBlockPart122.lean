module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne122 : firstRangeCheck firstBlockOk 122 1 = true := by decide +kernel
#print axioms firstBlockOne122

theorem firstBlockOne123 : firstRangeCheck firstBlockOk 123 1 = true := by decide +kernel
#print axioms firstBlockOne123

theorem firstBlockOne124 : firstRangeCheck firstBlockOk 124 1 = true := by decide +kernel
#print axioms firstBlockOne124

theorem firstBlockOne125 : firstRangeCheck firstBlockOk 125 1 = true := by decide +kernel
#print axioms firstBlockOne125

end Conjectures.Erdos.P931.FourThree
