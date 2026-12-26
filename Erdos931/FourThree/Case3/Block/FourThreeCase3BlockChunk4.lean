module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block4Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk4 : case3RangeCheck case3BlockOk 8 2 = true :=
  case3RangeCheck_join case3BlockOk 8 1 1 case3PortBlockOne8 case3PortBlockOne9

#print axioms case3BlockChunk4

end Conjectures.Erdos.P931.FourThree
