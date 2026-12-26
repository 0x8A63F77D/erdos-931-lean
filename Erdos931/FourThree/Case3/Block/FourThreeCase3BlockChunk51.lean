module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block51Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk51 : case3RangeCheck case3BlockOk 102 2 = true :=
  case3RangeCheck_join case3BlockOk 102 1 1 case3PortBlockOne102 case3PortBlockOne103

#print axioms case3BlockChunk51

end Conjectures.Erdos.P931.FourThree
