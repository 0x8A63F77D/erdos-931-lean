module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block14Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk14 : case3RangeCheck case3BlockOk 28 2 = true :=
  case3RangeCheck_join case3BlockOk 28 1 1 case3PortBlockOne28 case3PortBlockOne29

#print axioms case3BlockChunk14

end Conjectures.Erdos.P931.FourThree
