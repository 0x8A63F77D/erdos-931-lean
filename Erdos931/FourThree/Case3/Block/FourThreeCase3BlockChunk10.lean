module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block10Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk10 : case3RangeCheck case3BlockOk 20 2 = true :=
  case3RangeCheck_join case3BlockOk 20 1 1 case3PortBlockOne20 case3PortBlockOne21

#print axioms case3BlockChunk10

end Conjectures.Erdos.P931.FourThree
