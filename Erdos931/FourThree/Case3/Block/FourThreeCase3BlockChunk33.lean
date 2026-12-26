module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block33Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk33 : case3RangeCheck case3BlockOk 66 2 = true :=
  case3RangeCheck_join case3BlockOk 66 1 1 case3PortBlockOne66 case3PortBlockOne67

#print axioms case3BlockChunk33

end Conjectures.Erdos.P931.FourThree
