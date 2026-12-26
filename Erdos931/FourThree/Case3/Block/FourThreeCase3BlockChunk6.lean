module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block6Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk6 : case3RangeCheck case3BlockOk 12 2 = true :=
  case3RangeCheck_join case3BlockOk 12 1 1 case3PortBlockOne12 case3PortBlockOne13

#print axioms case3BlockChunk6

end Conjectures.Erdos.P931.FourThree
