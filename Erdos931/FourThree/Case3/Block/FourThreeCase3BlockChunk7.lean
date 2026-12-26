module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block7Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk7 : case3RangeCheck case3BlockOk 14 2 = true :=
  case3RangeCheck_join case3BlockOk 14 1 1 case3PortBlockOne14 case3PortBlockOne15

#print axioms case3BlockChunk7

end Conjectures.Erdos.P931.FourThree
