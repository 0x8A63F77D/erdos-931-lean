module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block62Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk62 : case3RangeCheck case3BlockOk 124 2 = true :=
  case3RangeCheck_join case3BlockOk 124 1 1 case3PortBlockOne124 case3PortBlockOne125

#print axioms case3BlockChunk62

end Conjectures.Erdos.P931.FourThree
