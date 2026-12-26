module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block18Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk18 : case3RangeCheck case3BlockOk 36 2 = true :=
  case3RangeCheck_join case3BlockOk 36 1 1 case3PortBlockOne36 case3PortBlockOne37

#print axioms case3BlockChunk18

end Conjectures.Erdos.P931.FourThree
