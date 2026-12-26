module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block35Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk35 : case3RangeCheck case3BlockOk 70 2 = true :=
  case3RangeCheck_join case3BlockOk 70 1 1 case3PortBlockOne70 case3PortBlockOne71

#print axioms case3BlockChunk35

end Conjectures.Erdos.P931.FourThree
