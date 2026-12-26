module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3Block16Port0

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockChunk16 : case3RangeCheck case3BlockOk 32 2 = true :=
  case3RangeCheck_join case3BlockOk 32 1 1 case3PortBlockOne32 case3PortBlockOne33

#print axioms case3BlockChunk16

end Conjectures.Erdos.P931.FourThree
