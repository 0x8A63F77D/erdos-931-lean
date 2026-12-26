module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block9Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk9 : case3RangeCheck case3BlockOk 18 2 = true :=
  case3RangeCheck_join case3BlockOk 18 1 1 case3PortBlockOne18 case3PortBlockOne19

#print axioms case3BlockChunk9

end Conjectures.Erdos.P931.FourThree
