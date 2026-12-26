module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne52 : firstRangeCheck firstBlockOk 52 1 = true := by decide +kernel
#print axioms firstBlockOne52

theorem firstBlockOne53 : firstRangeCheck firstBlockOk 53 1 = true := by decide +kernel
#print axioms firstBlockOne53

theorem firstBlockOne54 : firstRangeCheck firstBlockOk 54 1 = true := by decide +kernel
#print axioms firstBlockOne54

theorem firstBlockOne55 : firstRangeCheck firstBlockOk 55 1 = true := by decide +kernel
#print axioms firstBlockOne55

end Conjectures.Erdos.P931.FourThree
