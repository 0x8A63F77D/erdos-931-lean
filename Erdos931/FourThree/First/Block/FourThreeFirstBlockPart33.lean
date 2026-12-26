module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne33 : firstRangeCheck firstBlockOk 33 1 = true := by decide +kernel
#print axioms firstBlockOne33

theorem firstBlockOne34 : firstRangeCheck firstBlockOk 34 1 = true := by decide +kernel
#print axioms firstBlockOne34

theorem firstBlockOne35 : firstRangeCheck firstBlockOk 35 1 = true := by decide +kernel
#print axioms firstBlockOne35

theorem firstBlockOne36 : firstRangeCheck firstBlockOk 36 1 = true := by decide +kernel
#print axioms firstBlockOne36

theorem firstBlockOne37 : firstRangeCheck firstBlockOk 37 1 = true := by decide +kernel
#print axioms firstBlockOne37

end Conjectures.Erdos.P931.FourThree
