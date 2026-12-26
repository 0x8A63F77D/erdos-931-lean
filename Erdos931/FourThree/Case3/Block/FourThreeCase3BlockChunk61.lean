module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block61Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk61 : case3RangeCheck case3BlockOk 122 2 = true :=
  case3RangeCheck_join case3BlockOk 122 1 1 case3PortBlockOne122 case3PortBlockOne123

#print axioms case3BlockChunk61

end Conjectures.Erdos.P931.FourThree
