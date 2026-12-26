module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne24 : firstRangeCheck firstBlockOk 24 1 = true := by decide +kernel
#print axioms firstBlockOne24

theorem firstBlockOne25 : firstRangeCheck firstBlockOk 25 1 = true := by decide +kernel
#print axioms firstBlockOne25

theorem firstBlockOne26 : firstRangeCheck firstBlockOk 26 1 = true := by decide +kernel
#print axioms firstBlockOne26

theorem firstBlockOne27 : firstRangeCheck firstBlockOk 27 1 = true := by decide +kernel
#print axioms firstBlockOne27

end Conjectures.Erdos.P931.FourThree
