module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block60Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk60 : case3RangeCheck case3BlockOk 120 2 = true :=
  case3RangeCheck_join case3BlockOk 120 1 1 case3PortBlockOne120 case3PortBlockOne121

#print axioms case3BlockChunk60

end Conjectures.Erdos.P931.FourThree
