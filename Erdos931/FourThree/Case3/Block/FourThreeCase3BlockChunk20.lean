module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block20Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk20 : case3RangeCheck case3BlockOk 40 2 = true :=
  case3RangeCheck_join case3BlockOk 40 1 1 case3PortBlockOne40 case3PortBlockOne41

#print axioms case3BlockChunk20

end Conjectures.Erdos.P931.FourThree
