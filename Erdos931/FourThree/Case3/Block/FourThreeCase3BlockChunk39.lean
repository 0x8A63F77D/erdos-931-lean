module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block39Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk39 : case3RangeCheck case3BlockOk 78 2 = true :=
  case3RangeCheck_join case3BlockOk 78 1 1 case3PortBlockOne78 case3PortBlockOne79

#print axioms case3BlockChunk39

end Conjectures.Erdos.P931.FourThree
