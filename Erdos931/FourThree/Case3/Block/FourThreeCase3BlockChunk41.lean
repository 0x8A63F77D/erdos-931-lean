module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block41Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk41 : case3RangeCheck case3BlockOk 82 2 = true :=
  case3RangeCheck_join case3BlockOk 82 1 1 case3PortBlockOne82 case3PortBlockOne83

#print axioms case3BlockChunk41

end Conjectures.Erdos.P931.FourThree
