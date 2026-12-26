module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block21Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk21 : case3RangeCheck case3BlockOk 42 2 = true :=
  case3RangeCheck_join case3BlockOk 42 1 1 case3PortBlockOne42 case3PortBlockOne43

#print axioms case3BlockChunk21

end Conjectures.Erdos.P931.FourThree
