module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block22Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk22 : case3RangeCheck case3BlockOk 44 2 = true :=
  case3RangeCheck_join case3BlockOk 44 1 1 case3PortBlockOne44 case3PortBlockOne45

#print axioms case3BlockChunk22

end Conjectures.Erdos.P931.FourThree
