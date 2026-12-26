module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne94 : firstRangeCheck firstBlockOk 94 1 = true := by decide +kernel
#print axioms firstBlockOne94

theorem firstBlockOne95 : firstRangeCheck firstBlockOk 95 1 = true := by decide +kernel
#print axioms firstBlockOne95

theorem firstBlockOne96 : firstRangeCheck firstBlockOk 96 1 = true := by decide +kernel
#print axioms firstBlockOne96

theorem firstBlockOne97 : firstRangeCheck firstBlockOk 97 1 = true := by decide +kernel
#print axioms firstBlockOne97

end Conjectures.Erdos.P931.FourThree
