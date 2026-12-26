module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block1Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk1 : case3RangeCheck case3BlockOk 2 2 = true :=
  case3RangeCheck_join case3BlockOk 2 1 1 case3PortBlockOne2 case3PortBlockOne3

#print axioms case3BlockChunk1

end Conjectures.Erdos.P931.FourThree
