module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block34Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk34 : case3RangeCheck case3BlockOk 68 2 = true :=
  case3RangeCheck_join case3BlockOk 68 1 1 case3PortBlockOne68 case3PortBlockOne69

#print axioms case3BlockChunk34

end Conjectures.Erdos.P931.FourThree
