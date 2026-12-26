module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block2Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk2 : case3RangeCheck case3BlockOk 4 2 = true :=
  case3RangeCheck_join case3BlockOk 4 1 1 case3PortBlockOne4 case3PortBlockOne5

#print axioms case3BlockChunk2

end Conjectures.Erdos.P931.FourThree
