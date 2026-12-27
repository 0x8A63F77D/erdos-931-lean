module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockOne0 : firstRangeCheck firstBlockOk 0 1 = true :=
  firstFastBlock_one 0 (firstFastBlock_sound 0 (by decide +kernel))

#print axioms firstBlockOne0

end Conjectures.Erdos.P931.FourThree
