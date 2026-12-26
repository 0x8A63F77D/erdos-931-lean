module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block11Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk11 : case3RangeCheck case3BlockOk 22 2 = true :=
  case3RangeCheck_join case3BlockOk 22 1 1 case3PortBlockOne22 case3PortBlockOne23

#print axioms case3BlockChunk11

end Conjectures.Erdos.P931.FourThree
