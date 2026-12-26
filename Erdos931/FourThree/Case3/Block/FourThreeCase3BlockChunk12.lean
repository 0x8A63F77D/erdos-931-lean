module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block12Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk12 : case3RangeCheck case3BlockOk 24 2 = true :=
  case3RangeCheck_join case3BlockOk 24 1 1 case3PortBlockOne24 case3PortBlockOne25

#print axioms case3BlockChunk12

end Conjectures.Erdos.P931.FourThree
