module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block13Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk13 : case3RangeCheck case3BlockOk 26 2 = true :=
  case3RangeCheck_join case3BlockOk 26 1 1 case3PortBlockOne26 case3PortBlockOne27

#print axioms case3BlockChunk13

end Conjectures.Erdos.P931.FourThree
