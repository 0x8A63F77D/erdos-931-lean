module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block63Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk63 : case3RangeCheck case3BlockOk 126 2 = true :=
  case3RangeCheck_join case3BlockOk 126 1 1 case3PortBlockOne126 case3PortBlockOne127

#print axioms case3BlockChunk63

end Conjectures.Erdos.P931.FourThree
