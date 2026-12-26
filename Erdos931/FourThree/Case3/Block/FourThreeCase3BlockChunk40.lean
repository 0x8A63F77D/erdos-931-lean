module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block40Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk40 : case3RangeCheck case3BlockOk 80 2 = true :=
  case3RangeCheck_join case3BlockOk 80 1 1 case3PortBlockOne80 case3PortBlockOne81

#print axioms case3BlockChunk40

end Conjectures.Erdos.P931.FourThree
