module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block17Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk17 : case3RangeCheck case3BlockOk 34 2 = true :=
  case3RangeCheck_join case3BlockOk 34 1 1 case3PortBlockOne34 case3PortBlockOne35

#print axioms case3BlockChunk17

end Conjectures.Erdos.P931.FourThree
