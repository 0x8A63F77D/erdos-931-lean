module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block42Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk42 : case3RangeCheck case3BlockOk 84 2 = true :=
  case3RangeCheck_join case3BlockOk 84 1 1 case3PortBlockOne84 case3PortBlockOne85

#print axioms case3BlockChunk42

end Conjectures.Erdos.P931.FourThree
