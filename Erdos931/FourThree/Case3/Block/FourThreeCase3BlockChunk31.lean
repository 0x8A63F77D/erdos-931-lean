module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block31Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk31 : case3RangeCheck case3BlockOk 62 2 = true :=
  case3RangeCheck_join case3BlockOk 62 1 1 case3PortBlockOne62 case3PortBlockOne63

#print axioms case3BlockChunk31

end Conjectures.Erdos.P931.FourThree
