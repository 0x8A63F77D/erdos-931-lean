module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block3Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk3 : case3RangeCheck case3BlockOk 6 2 = true :=
  case3RangeCheck_join case3BlockOk 6 1 1 case3PortBlockOne6 case3PortBlockOne7

#print axioms case3BlockChunk3

end Conjectures.Erdos.P931.FourThree
