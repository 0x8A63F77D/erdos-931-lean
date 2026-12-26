module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne38 : firstRangeCheck firstBlockOk 38 1 = true := by decide +kernel
#print axioms firstBlockOne38

theorem firstBlockOne39 : firstRangeCheck firstBlockOk 39 1 = true := by decide +kernel
#print axioms firstBlockOne39

theorem firstBlockOne40 : firstRangeCheck firstBlockOk 40 1 = true := by decide +kernel
#print axioms firstBlockOne40

theorem firstBlockOne41 : firstRangeCheck firstBlockOk 41 1 = true := by decide +kernel
#print axioms firstBlockOne41

end Conjectures.Erdos.P931.FourThree
