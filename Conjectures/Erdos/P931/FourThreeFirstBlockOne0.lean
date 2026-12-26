module
public import Conjectures.Erdos.P931.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne0 : firstRangeCheck firstBlockOk 0 1 = true := by decide +kernel

#print axioms firstBlockOne0

end Conjectures.Erdos.P931.FourThree
