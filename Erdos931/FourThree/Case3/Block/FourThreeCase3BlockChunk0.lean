module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block0Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk0 : case3RangeCheck case3BlockOk 0 2 = true :=
  case3RangeCheck_join case3BlockOk 0 1 1 case3PortBlockOne0 case3PortBlockOne1

#print axioms case3BlockChunk0

end Conjectures.Erdos.P931.FourThree
