module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block19Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk19 : case3RangeCheck case3BlockOk 38 2 = true :=
  case3RangeCheck_join case3BlockOk 38 1 1 case3PortBlockOne38 case3PortBlockOne39

#print axioms case3BlockChunk19

end Conjectures.Erdos.P931.FourThree
