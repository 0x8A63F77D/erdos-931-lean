module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block37Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk37 : case3RangeCheck case3BlockOk 74 2 = true :=
  case3RangeCheck_join case3BlockOk 74 1 1 case3PortBlockOne74 case3PortBlockOne75

#print axioms case3BlockChunk37

end Conjectures.Erdos.P931.FourThree
