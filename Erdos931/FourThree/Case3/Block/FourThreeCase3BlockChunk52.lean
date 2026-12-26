module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block52Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk52 : case3RangeCheck case3BlockOk 104 2 = true :=
  case3RangeCheck_join case3BlockOk 104 1 1 case3PortBlockOne104 case3PortBlockOne105

#print axioms case3BlockChunk52

end Conjectures.Erdos.P931.FourThree
