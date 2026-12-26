module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block48Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk48 : case3RangeCheck case3BlockOk 96 2 = true :=
  case3RangeCheck_join case3BlockOk 96 1 1 case3PortBlockOne96 case3PortBlockOne97

#print axioms case3BlockChunk48

end Conjectures.Erdos.P931.FourThree
