module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne108 : firstRangeCheck firstBlockOk 108 1 = true := by decide +kernel
#print axioms firstBlockOne108

theorem firstBlockOne109 : firstRangeCheck firstBlockOk 109 1 = true := by decide +kernel
#print axioms firstBlockOne109

theorem firstBlockOne110 : firstRangeCheck firstBlockOk 110 1 = true := by decide +kernel
#print axioms firstBlockOne110

theorem firstBlockOne111 : firstRangeCheck firstBlockOk 111 1 = true := by decide +kernel
#print axioms firstBlockOne111

end Conjectures.Erdos.P931.FourThree
