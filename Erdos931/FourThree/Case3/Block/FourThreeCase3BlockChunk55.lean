module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block55Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk55 : case3RangeCheck case3BlockOk 110 2 = true :=
  case3RangeCheck_join case3BlockOk 110 1 1 case3PortBlockOne110 case3PortBlockOne111

#print axioms case3BlockChunk55

end Conjectures.Erdos.P931.FourThree
