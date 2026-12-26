module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block25Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk25 : case3RangeCheck case3BlockOk 50 2 = true :=
  case3RangeCheck_join case3BlockOk 50 1 1 case3PortBlockOne50 case3PortBlockOne51

#print axioms case3BlockChunk25

end Conjectures.Erdos.P931.FourThree
