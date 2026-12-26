module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block65Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk65 : case3RangeCheck case3BlockOk 130 2 = true :=
  case3RangeCheck_join case3BlockOk 130 1 1 case3PortBlockOne130 case3PortBlockOne131

#print axioms case3BlockChunk65

end Conjectures.Erdos.P931.FourThree
