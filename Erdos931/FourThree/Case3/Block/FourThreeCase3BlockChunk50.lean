module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block50Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk50 : case3RangeCheck case3BlockOk 100 2 = true :=
  case3RangeCheck_join case3BlockOk 100 1 1 case3PortBlockOne100 case3PortBlockOne101

#print axioms case3BlockChunk50

end Conjectures.Erdos.P931.FourThree
