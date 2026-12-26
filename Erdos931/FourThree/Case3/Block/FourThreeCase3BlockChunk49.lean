module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block49Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk49 : case3RangeCheck case3BlockOk 98 2 = true :=
  case3RangeCheck_join case3BlockOk 98 1 1 case3PortBlockOne98 case3PortBlockOne99

#print axioms case3BlockChunk49

end Conjectures.Erdos.P931.FourThree
