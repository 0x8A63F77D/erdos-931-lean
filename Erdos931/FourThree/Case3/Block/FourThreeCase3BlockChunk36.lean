module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block36Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk36 : case3RangeCheck case3BlockOk 72 2 = true :=
  case3RangeCheck_join case3BlockOk 72 1 1 case3PortBlockOne72 case3PortBlockOne73

#print axioms case3BlockChunk36

end Conjectures.Erdos.P931.FourThree
