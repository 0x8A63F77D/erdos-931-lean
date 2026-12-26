module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block53Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk53 : case3RangeCheck case3BlockOk 106 2 = true :=
  case3RangeCheck_join case3BlockOk 106 1 1 case3PortBlockOne106 case3PortBlockOne107

#print axioms case3BlockChunk53

end Conjectures.Erdos.P931.FourThree
