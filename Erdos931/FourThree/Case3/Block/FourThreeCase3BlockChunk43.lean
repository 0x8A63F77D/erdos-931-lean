module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block43Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk43 : case3RangeCheck case3BlockOk 86 2 = true :=
  case3RangeCheck_join case3BlockOk 86 1 1 case3PortBlockOne86 case3PortBlockOne87

#print axioms case3BlockChunk43

end Conjectures.Erdos.P931.FourThree
