module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block26Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk26 : case3RangeCheck case3BlockOk 52 2 = true :=
  case3RangeCheck_join case3BlockOk 52 1 1 case3PortBlockOne52 case3PortBlockOne53

#print axioms case3BlockChunk26

end Conjectures.Erdos.P931.FourThree
