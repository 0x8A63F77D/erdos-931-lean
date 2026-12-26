module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block5Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk5 : case3RangeCheck case3BlockOk 10 2 = true :=
  case3RangeCheck_join case3BlockOk 10 1 1 case3PortBlockOne10 case3PortBlockOne11

#print axioms case3BlockChunk5

end Conjectures.Erdos.P931.FourThree
