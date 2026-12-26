module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block64Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk64 : case3RangeCheck case3BlockOk 128 2 = true :=
  case3RangeCheck_join case3BlockOk 128 1 1 case3PortBlockOne128 case3PortBlockOne129

#print axioms case3BlockChunk64

end Conjectures.Erdos.P931.FourThree
